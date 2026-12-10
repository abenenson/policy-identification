# When passive simulation runs identify whether a policy change pays

[![Lean CI](https://github.com/abenenson/policy-identification/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/policy-identification/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/policy-identification)](https://github.com/abenenson/policy-identification/releases/latest)

**How many simulation runs does it take to learn whether a policy change pays?**

In simulation-based program equilibrium, a player's program can run another program before returning its own answer. Picture a network of such programs. When invoked, each either returns its own hidden sign, +1 or −1, or calls a neighbor and passes that neighbor's answer back. An observer can start runs at chosen players and sees only the final answers. The calls inside, the hidden signs and the random coins stay invisible. The signs are fixed for an episode, while every run draws fresh coins. The observer wants to know whether installing constant +1 at one player increases the chance of a +1 answer at another by more than the price paid, compared with installing constant −1 for free. Which experiments are enough?

> **Theorem (passive identification).** Let n ≥ 3 labelled players route with nonnegative weights, no self-calls and row sums at most 0 < p < 1, and let the hidden signs be independent and fair. The exact answer laws of all experiments with at most t runs per episode, and at most r of them at any one player, identify the routing if and only if t ≥ 4 and r ≥ 3. Two players need (2, 2). For n ≥ 3, if t < 4 or r < 3, then for every distinct command–outcome pair and every 0 < c < p, two networks give identical permitted answer laws yet strictly prefer opposite commands under both rules: the causal value and the value conditioned on the command player's baseline proposal. This persists across unlimited independently reset episodes, for every capped adaptive schedule, including randomized ones with an independent private seed whose seed-to-transcript-law map is almost everywhere measurable.

[Lean: interpreter identification](PolicyIdentification/Runs.lean#L87) · [Decision reversals](PolicyIdentification/Command.lean#L220) · [Unlimited episodes](PolicyIdentification/Episodes.lean#L198)

![Two directed triangles on players 0, 1 and 2: the forward cycle 0 → 1 → 2 → 0 and the reverse cycle 0 → 2 → 1 → 0](paper/triangles.png)

**Figure.** The two networks behind the lower bound. Each arrow is a call with probability a, and each player stops with probability 1 − a. Below either cutoff, every permitted experiment gives the two orientations identical answer laws. With the command at 0 and the outcome at 1, a root at 1 needs two calls to reach 0 in the forward network and one in the reverse.

- **How four runs work.** Pairs and repeated-label quartets suffice, using O(n³) designs. At installation S, the conditional mean answers satisfy Y = QY + DS, where D is the diagonal matrix of stopping probabilities. Across installations, the coordinates of S are independent fair signs. Capping repeats at three hides every pure fourth moment. The paper recovers those entries by inverse-covariance contraction.
- **Biased signs.** With independent signs of common known mean m, 0 < |m| < 1, the sharp cutoff for n ≥ 3 drops to (3, 2), both for the routing and for each decision at every interior price.
- **Unknown, correlated installations.** When the law of the hidden signs is unknown, a candidate routing fits the (4, 3) data exactly when its possible stopping vectors include every stopping vector occupied with positive probability in the generating network. Full support, or positive mass on the n installations with one negative sign, then identifies it.
- **Adaptive programs.** If programs may adapt their calls, the decision can be hidden from every probe design. Lean verifies a terminating three-player example with expected direct-call bound 1/2, and a written construction covers every positive bound.
- **Grounded in executions.** The stack interpreter of [program-equilibrium](https://github.com/abenenson/program-equilibrium) gives the answer law for each fixed root list. Adaptive schedules use those laws with fresh independent installations.

## Paper

**When passive simulation runs identify whether a policy change pays.** Adam Benenson, 2026. [PDF](paper/policy-identification.pdf) · [LaTeX source](paper/policy-identification.tex)

The paper gives the proofs, finite-sample decision intervals and a comparison with prior identification results in §9. Each theorem's heading in the paper says whether Lean verifies it or the proof is written. To cite this work, use GitHub's *Cite this repository* button or the entry below.

```bibtex
@misc{benenson2026policyidentification,
  author       = {Adam Benenson},
  title        = {When passive simulation runs identify whether a policy change pays},
  year         = {2026},
  howpublished = {\url{https://github.com/abenenson/policy-identification}},
  note         = {Paper and Lean formalization, version 1.0.0}
}
```

## Build

With Elan, Bash and Python 3.10 or later installed, run these commands from the repository root.

```sh
lake exe cache get
bash scripts/check.sh
```

The first command fetches the Mathlib build for the pinned Lean 4.36.0 toolchain. The check script builds the library with warnings as errors, audits the declarations listed in [Verify.lean](Verify.lean) and runs the exact-arithmetic examples. The numerical checks compare all triangle observations in the two-per-label pool, reconstruct the causal and evidential thresholds, and complete the fourth diagonals on asymmetric four-player routings and the empty graph. [Check script](scripts/check.sh) · [Exact examples](scripts/check_pilot.py)

To use the library from another Lean project, add this dependency to its `lakefile.toml`.

```toml
[[require]]
name = "policy-identification"
git = "https://github.com/abenenson/policy-identification"
rev = "v1.0.0"
```

## The experiment

Fix $n\ge2$ labelled players and $0<p<1$. Let $Q$ be a nonnegative $n\times n$ matrix with zero diagonal and every row sum at most $p$. At the start of an episode install a private sign $S_i$ at each player, independently and uniformly from $\{-1,+1\}$. A fresh invocation of $i$ calls $j$ with probability $Q_{ij}$ and copies the reply. With the remaining probability it returns $S_i$. The signs persist throughout the episode. The probability of making at least $k$ successive calls is at most $p^k$, so each root returns almost surely.

The observer sees the answers at its chosen roots. Subcalls, durations, the installed fallback vector and the programs’ random seeds are hidden. By definition of the experiment, each list position is an independent root execution of the installed profile conditional on the one shared sign installation per episode. Write $Q\sim_{t,r}R$ for agreement on the probability of **every answer sequence of every permitted list**.

For $n\ge3$, the interpreter identification theorem states, for all such $p$ and all nonnegative integer budgets $t,r$,

$$
\bigl[\forall Q,R,\quad Q\sim_{t,r}R \implies Q=R\bigr]
\quad\Longleftrightarrow\quad t\ge4 \text{ and } r\ge3 .
$$

For $n=2$, the right side is $t\ge2$ and $r\ge2$. This classification also holds with rational routing weights. A single directed edge and its reversal have identical singleton laws and the same distinct-label correlation, but repeating a root can distinguish them. [Two-player proof](PolicyIdentification/TwoPlayers.lean)

The observer may pool laws of different lists across installations. To measure a second moment at one label, however, it must run that root twice in the same episode. Saving and rereading an answer gives its square identically one, and moving the second run to a new episode resamples the hidden signs.

## Why four runs suffice

Let $D_{ii}=1-\sum_jQ_{ij}$ with off-diagonal entries zero. At a fixed installation, compile each row to a program that samples one neighbour or stops. The fresh-subcall return law holds under any suspended stack. Its first-step equation gives $B=D+QB$, where $B_{ih}$ is the probability that a root at $i$ stops at $h$. This endpoint law can be read from the interpreter by installing true only at $h$. Row contraction and the positive diagonal of $D$ imply that $B=(I-Q)^{-1}D$ is invertible.

The conditional mean vector of signed answers is $Y=BS$. A product of fresh answers has expectation equal to the corresponding mixed moment of $Y$, even for repeated labels. The interpreter proof evaluates the product event at a common finite horizon, takes the supremum, and averages over the shared signs.

1. Pair lists give $G=BB^{\mathsf T}$. For each quartet, subtract its fourth moment from the sum of the three covariance pairings and divide by two. This gives $T_{ijkl}=\sum_h B_{ih}B_{jh}B_{kh}B_{lh}$. The raw fourth cumulant is $-2T$. Every quartet except $(i,i,i,i)$ fits the minimal budgets. The three repeated-label patterns suffice.
2. Since $B^{\mathsf T}G^{-1}B=I$, contracting the last two indices of $T$ with $G^{-1}$ yields $G_{ij}$. At $j=i$, the only missing entry is $T_{iiii}$. Its coefficient $(G^{-1})_{ii}$ is the squared norm of a nonzero column of $B^{-1}$. This recovers every pure fourth diagonal.
3. If $B'$ has the same pair matrix and fourth tensor, $B^{-1}B'$ is orthogonal and preserves the sum of fourth powers. Each row has both squared norm and sum of fourth powers one. Its distinct squared coordinates have pairwise product zero, forcing a signed permutation. Nonnegativity and a positive entry in every column fix the signs.
4. In column $h$ the first-step equation bounds every off-diagonal entry by $p$ times the column maximum, while $B_{hh}\ge D_{hh}>0$. The row attaining the maximum therefore labels the source. Finally $B^{-1}=D^{-1}(I-Q)$ and looplessness gives $`Q_{ij}=-(B^{-1})_{ij}/(B^{-1})_{ii}`$ for $i\ne j$.

**Fewer designs suffice.** Write $`T_i=(T_{iikl})_{kl}`$. The columns of $B$ are common eigenvectors of $T_iG^{-1}$, with eigenvalues $`B_{ih}^2`$. For another compatible channel $C$, a nonzero entry $(B^{-1}C)_{hk}$ would force columns $h$ and $k$ to agree at every row. Each column peaks strictly at its own label, so $h=k$. The row sums fix the remaining scale. Thus one signed product mean for each pair and mixed quartet with a repeated label suffices, using $n^2(n+1)/2$ distinct lists up to order. [Reduced design theorem](PolicyIdentification/Reduced.lean)

Repeated coin-flip moments come from Tian, Kong and Valiant. The signed-permutation argument specializes fourth-cumulant ICA in the tradition of Comon. Lacerda and coauthors study orientation ambiguity in cyclic linear non-Gaussian models. The sharp pair of probe cutoffs combines the limited binary experiment, completion of its missing diagonals, identification of the stopping labels and a matching pair of networks below either budget. [Coin-flip moments](https://theory.stanford.edu/~valiant/papers/bernoulli_param.pdf) · [Independent component analysis](https://doi.org/10.1016/0165-1684%2894%2990029-9) · [Cyclic models](https://auai.org/uai2008/UAI_camera_ready/lacerda.pdf)

## Why both cutoffs are necessary

For every real $0<a\le p$, take a triangle $0\to1\to2\to0$ with weight $a$ on each edge and compare it with the reversed triangle. Extra players stop immediately. Both models are invariant under rotation and global sign reversal. Reflection exchanges them.

* **At most three total runs.** Odd moments vanish. The only nonconstant even moments are squares and pair products, each unchanged by reflection.
* **At most two runs per label, however large the total budget.** A triangle moment has three exponents from $\{0,1,2\}$. If all three differ their sum is odd. Thus each even-degree triple has a repeated exponent and its reflection is a rotation. This proves agreement through the full two-per-label pool, including order six. Isolated players contribute independent identical factors.

Every fixed-list probability is an average of products of factors $(1+xY_i)/2$, with $x$ the prescribed sign. Expanding the product transfers moment agreement to full joint-law agreement. Choosing rational $a$ gives the counterexample in the rational-weight subclass.

At the identifying budgets the single list $(0,0,0,1)$ distinguishes these particular triangles for every $0<a\le p$. The forward-minus-reverse difference in its expected product of four signed answers is

$$
\frac{2a(1-a)^3(1+a)}{(1+a+a^2)^3}.
$$

For $p\ge1/2$, take $a=1/2$. The forward moment is $2/7$ and the reverse moment is $86/343$. The uniform recovery proof combines laws from different lists.

## What if the installation law is unknown?

The candidate and generating networks may have different, unknown laws on the sign cube. Let $B_Q$ and $B_R$ be their stopping matrices. Lean proves that $Q$ fits the $(4,3)$ data generated by $R$ exactly when every occupied vector $B_Rs$ is some $B_Qs'$. In that case one choice of installation law fits **all** finite lists at once. For each compatible routing, the entry probability and the one- and two-root laws at the target and outcome labels determine both command values, with a positive proposal probability for the sampling interpretation of conditioning. The fitted routing set is already exact even when the signs are degenerate. Full support gives unique routing at the same sharp budgets as fair signs. With two players, any positive probability that the signs disagree suffices at $(2,2)$. [Compatible routings](PolicyIdentification/HiddenLaw.lean)

For independent signs with a common signed mean $m$, $0<|m|<1$, the third central moments give the slice $`B\,\mathrm{diag}(B_{i\cdot})\,B^{\top}`$ after rescaling. Its contraction against $(BB^\mathsf{T})^{-1}$ completes the missing diagonal. Both gains equal their fair-sign values. For any distinct pair and each $0<c<p$ on three or more players, $(3,2)$ is the sharp cutoff for either specified strict choice. The reversed triangles agree below either of these budgets. [Sharp biased-sign cutoff](PolicyIdentification/Skew.lean)

## Adaptive experiments and unlimited episodes

Fix a deterministic query tree and a proposed string of answers. If the string reaches a leaf, it determines a single list of labels along that path. At fixed $S$ the leaf and the corresponding fixed-list outcome have the same product of bit probabilities. Averaging over $S$ preserves equality. Other strings have mass zero. A randomized tree averages these probabilities over its private seed. Both caps must hold at every leaf.

Lean also proves equality of the **entire infinite transcript law**. The external observer’s experiment tree and episode schedule consume the abstract answer law. The interpreter bridge identifies each fixed-list probability in that law with the probability of the corresponding stack executions. Each episode has a fresh independent installation. At every history, fixed-list agreement gives identical distributions on the next tree’s leaves and hence equal trajectory measures. A randomized schedule may share a private seed across episodes, independent of installations and execution coins, with a probability law $\mu$ and a $\mu$-almost-everywhere measurable seed-to-transcript-law map. For three or more players, if $t<4$ or $r<3$, every prescribed price $0<c<p$ and distinct pair admit two networks reversing both strict choices even given all these infinite transcript laws. [Transcript theorems](PolicyIdentification/Episodes.lean)

## What changes when a program is replaced?

A baseline run at $i$ proposes a binary command $A$. Replace the code at $i$ by the constant $A$ and execute $j$ with fresh coins in the same installation. The payoff is one for a positive answer at $j$, minus cost $c$ when $A$ is positive. Substitution changes every subsequent invocation of $i$, including recursive calls. Lean proves that this interpreter operation is exactly zeroing row $i$ and installing the commanded bit.

Write $H_{ji}$ for the original probability of first entry into $i$ from $j$. The entry event includes the starting root. At other roots, removing the suspended copying frame preserves the child’s first-entry probabilities. The first-step equation and first-hit uniqueness identify $H$ and give $H_{ji}\le p$ for $j\ne i$. Forcing the positive command versus the negative one gives causal gain $H_{ji}-c$. Conditioning on the baseline proposal in the same protocol gives action-evidential gain $H_{ji}+G_{ij}-H_{ji}G_{ii}-c$.

For $i=0$, $j=1$ and $a=1/2\le p$, the benefits before cost are

| Benefit | Forward | Reverse |
|---|---:|---:|
| Causal | $1/4$ | $1/2$ |
| Evidential | $3/7$ | $4/7$ |

For three or more players, fix any two distinct labels and any real price $0<c<p$. Passive data decide either strict choice for that pair and price uniformly over all routings exactly at $(4,3)$. A triangle rate just above $c$ puts both forward benefits below $c$ and both reverse benefits above it. The evidential cutoff holds throughout $0<c<p(1+2p)/(1+p+p^2)$. For every $0<a\le p$, there is also a rational price reversing **both** rules. With $z=1+a+a^2$, the forward evidential benefit $a(1+2a^2)/z$ lies between $a^2$ and $a$, while the reverse evidential benefit $a(1+2a)/z$ exceeds $a$. At $a=1/2$, take $c=9/20$. On two players, $(2,2)$ is sharp for every specified off-diagonal causal choice at $0\le c<p$ and every evidential choice at $0<c<2p/(1+p)$. In every size, any single off-diagonal edge has the full routing cutoff, even to decide whether its weight exceeds a specified $0\le c<p$. [Individual decisions and edges](PolicyIdentification/TwoPlayers.lean)

**At zero price the rules need different data.** For any two distinct labels, the sharp causal cutoff is $(2,2)$. The pair covariance determines each root’s reachable set. The sharp evidential cutoff is $(2,1)$ because the intervention strictly pays exactly when the two labels have positive cross moment. [Zero-cost decisions](PolicyIdentification/Reachability.lean)

Lean gives the maximum off-diagonal evidential benefit in any size, $2p/(1+p)$, attained by two players copying each other at rate $p$. On exactly three players, the paper gives a written classification of expensive choices. For prices from $p(1+2p)/(1+p+p^2)$ up to the maximum (excluded), the sharp cutoff falls to $(4,2)$. For four or more players in this range, Proposition 9 gives a written proof that $(4,2)$ is necessary. The Lean identification theorem gives sufficiency of $(4,3)$. [Price ceiling](PolicyIdentification/Price.lean) · [Paper](paper/policy-identification.pdf)

**When only the target and outcome can be queried.** If both candidate laws put positive mass on the installation with only the target negative, observing those two labels alone suffices for both command values. Lean proves an upper bound of $2^{n+1}$ runs. The paper proves that even a single causal choice at a specified $0<c<p$ can require $2^{n-2}$ runs for $n\ge3$, with full support on both sides. Under fair independence, the paper’s written bound is $2n$, and its worst-case linear order is necessary when the row budget may vary with $n$. [Two-root theorem](PolicyIdentification/TwoRoots.lean)

**Why all causal choices determine the routing.** Knowing whether the positive command strictly pays for every ordered pair at every rational cost determines $H$ by density. Put $v_i=B_{ii}$. The first-entry factorization is $`B=H\,\mathrm{diag}(v)`$, so $H$ is invertible and $Hv=\mathbf 1$ by the row sums of $B$. Recovering $v=H^{-1}\mathbf 1$ recovers $B$ and then $Q$. For three or more players, the upper identification theorem and the triangle reversals give the sharp cutoff $(4,3)$ for all strict choices at rational costs under either rule separately.

**Evidential gain is at least causal gain.** Lean proves the inequality for every pair and cost under independent fair signs. For independent signs with a common mean $-1<m<1$, the inequality is a written consequence of the gain invariance proved by `Skew.command_gains`. Its path interpretation writes $K=B_j-H_{ji}B_i$ for the stopping masses from $j$ along paths avoiding $i$. The strictness criterion is a written consequence of summing nonnegative terms. The premium $\sum_h K_h B_{ih}$ is positive exactly when some endpoint $h$ has both $K_h>0$ and $B_{ih}>0$. [Gain inequality](PolicyIdentification/Policy.lean)

## Scope

The identification theorems use exact single-episode laws. The independent-reset theorem constructs the infinite law separately. The paper also gives a written finite-sample guarantee. With independent installations per reduced design, an explicit simultaneous uncertainty interval determines each choice whose estimated gain clears its error margin. For a specified distinct pair, fixed size and row budget, interior price $0<c<p$ and independent fair signs, the worst-case episode count scales as the inverse square of the decision margin times $\log(1/\alpha)$ for error probability $0<\alpha\le1/4$. Lean proves that mixing fair installations with an all-positive installation scales every difference in list probabilities by the weight of the fair component. The paper uses this identity in a written proof that no finite episode count suffices uniformly over unknown full-support laws, even at a fixed positive causal margin.

**Hidden self-loops (proved in Lean).** Set each diagonal weight $W_{ii}$ to zero and divide the off-diagonal weights and stop probability in its row by $1-W_{ii}$. This preserves endpoint laws, first-entry probabilities and both command values in the stack interpreter. The normalized routing is identifiable at $(4,3)$, and the decision cutoff extends to networks with hidden self-loops. For a normalized row of sum $\sigma_i$, the compatible raw diagonal entries range from zero to $(p-\sigma_i)/(1-\sigma_i)$. Rows with slack can conceal a self-call even under unlimited probing. A program that sometimes calls only itself gives the same answers as immediate return. [Self-loop theorems](PolicyIdentification/SelfLoops.lean)

**Adaptive programs can conceal the decision at every budget.** In a terminating three-player example the root laws agree conditional on every installation. One caller compares a fresh reply with a reference and can ask for a second reply. Lean checks these programs at expected direct-call bound $1/2$, which also covers every looser bound. The paper gives a written construction for each $0<p<1$. At cost $7/64$ they require opposite strict commands under both rules. Lean verifies the stack executions, the budget and the substitutions. [Adaptive counterexample](PolicyIdentification/AdaptiveWitness.lean)

A second Lean witness uses only two active labels, one bit of reply state and at most two direct calls on any path. Conditional answer laws agree for every installation. After substitution the two thresholds are $1/4$ and $1/8$ under each rule, so price $3/16$ reverses both choices. [Two-call programs](PolicyIdentification/AdaptiveWitness.lean)

If all players share one fair fallback sign, every root returns it for every routing. Observing the signs would change the experiment: with the whole installation revealed, $B_{ih}=\mathbb E[X S_h\mid i]$ needs only one run per installation at the chosen label.

## Using the library

A client can turn agreement on interpreter runs into equality of command values directly.

```lean
import PolicyIdentification

open PolicyIdentification

example {n : ℕ} {p : ℝ} (Q R : PolicyIdentification.Routing (Fin n) p)
    (h : Execution.RunAgree Q R 4 3) : Execution.causal Q = Execution.causal R :=
  (Execution.interpreter_policy_values_eq Q R (by decide) (by decide) h).1
```

The protected names `PolicyIdentification.sign` (a Boolean return encoded as ±1) and `PolicyIdentification.Routing` require qualification when the namespace is open. The latter denotes the loopless copy network. The upstream `ProgramEquilibrium.Routing`
allows self-calls, and `SelfLoops.erase` gives its loopless representative.

The abstract `identification_iff` uses `Fin n` to place the triangle witness on the interpreter’s player labels, while its upper bound `weight_eq_of_agree` applies to any finite label type with decidable equality.

## Proofs

The declarations below are listed in audit order, relative to the `PolicyIdentification` namespace. [Verify.lean](Verify.lean)

| Result and source | Lean declarations |
|---|---|
| [Sharp cutoff for interpreter runs](PolicyIdentification/Runs.lean) | `Execution.interpreter_identification_iff`, `Execution.interpreter_identification_iff_rational`, `Execution.weight_eq_of_runAgree` |
| [Two-player cutoff](PolicyIdentification/TwoPlayers.lean) | `TwoPlayers.interpreter_identification_iff`, `TwoPlayers.interpreter_identification_iff_rational`, `TwoPlayers.fixed_causal_choice_iff`, `TwoPlayers.evidential_gain_two`, `TwoPlayers.fixed_evidential_choice_iff` |
| [Edge threshold](PolicyIdentification/TwoPlayers.lean) | `Execution.edge_threshold_by_size` |
| [Free choices](PolicyIdentification/Reachability.lean) | `Execution.free_causal_choice_iff`, `Execution.free_evidential_choice_iff` |
| [Evidential ceiling](PolicyIdentification/Price.lean) | `Execution.evidential_ceiling`, `Execution.evidential_ceiling_attained`, `Execution.causal_budget_at_price`, `Execution.evidential_budget_at_price` |
| [Size classification](PolicyIdentification/TwoPlayers.lean) | `Execution.identification_by_size` |
| [Unknown sign law](PolicyIdentification/HiddenLaw.lean) | `HiddenLaw.weight_eq_of_episode`, `HiddenLaw.identification_iff`, `HiddenLaw.fits_iff_vertices`, `HiddenLaw.fits_iff_unlimited`, `HiddenLaw.two_player_recovery`, `HiddenLaw.rareFair_difference`, `HiddenLaw.singleton_recovery` |
| [Command values under unknown signs](PolicyIdentification/HiddenCommand.lean) | `HiddenLaw.values_of_local_entry`, `HiddenLaw.command_values` |
| [Two observable labels](PolicyIdentification/TwoRoots.lean) | `HiddenLaw.entry_from_two_roots`, `HiddenLaw.two_root_values` |
| [Excitation upper bound](PolicyIdentification/TwoRoots.lean) | `HiddenLaw.all_but_one_recovery` |
| [Excitation lower bound](PolicyIdentification/Excitation.lean) | `HiddenLaw.insufficient_installations` |
| [Independent common bias](PolicyIdentification/Skew.lean) | `Skew.identification_iff`, `Skew.command_gains`, `Skew.fixed_choice_iff` |
| [Code-change decisions and values](PolicyIdentification/Command.lean) | `Execution.interpreter_causal_choices_iff`, `Execution.fixed_reversal`, `Execution.fixed_joint_reversal`, `Execution.fixed_evidential_choice_iff`, `Execution.fixed_causal_choice_iff`, `Execution.interpreter_evidential_choices_iff`, `Execution.choice_reversals`, `Execution.interpreter_policy_values_eq` |
| [Conditional and unconditional execution](PolicyIdentification/Compile.lean) | `Execution.root_step`, `Execution.root_channel`, `Execution.root_mass`, `Execution.subcall_mass`, `Execution.terminates`, `Execution.marked_endpoint` |
| [Fresh root lists](PolicyIdentification/Runs.lean) | `Execution.listReturns_eq_prod`, `Execution.episode_eq_jointMass` |
| [Reduced design family](PolicyIdentification/Reduced.lean) | `Execution.weight_eq_of_repeated_quartets`, `Execution.weight_eq_of_repeated_moments` |
| [Moments of fair signs](PolicyIdentification/Moments.lean) | `mean_pair`, `mean_four`, `Agree.fourth_off` |
| [Diagonal completion](PolicyIdentification/Completion.lean) | `fourth_trace`, `Agree.fourth_eq` |
| [Identification of labelled sources](PolicyIdentification/Identification.lean) | `signed_permutation`, `weight_eq_of_agree` |
| [Abstract cutoff and counterexamples](PolicyIdentification/Boundary.lean) | `identification_iff`, `identification_iff_rational`, `Triangle.agree`, `triangle_counterexample` |
| [Triangle experiments and incentives](PolicyIdentification/Reversal.lean) | `Triangle.quartet_gap`, `Triangle.half_quartet`, `Triangle.triangle_hit`, `Triangle.triangle_evidential_gain`, `Triangle.half_evidential_gain`, `Triangle.reversal`, `Triangle.quartet_distinguishes`, `Triangle.evidential_reversal`, `Triangle.half_joint_reversal`, `Triangle.joint_reversal` |
| [Adaptive leaf reduction](PolicyIdentification/Adaptive.lean) | `Experiment.leafMass_eq_mixture`, `Experiment.leafMass_eq_of_agree` |
| [Independent episodes and opposite choices](PolicyIdentification/Episodes.lean) | `Execution.leafLaw_eq_of_runAgree`, `Execution.transcriptLaw_eq_of_runAgree`, `Execution.mixedTranscriptLaw_probability`, `Execution.mixedTranscriptLaw_eq`, `Execution.transcript_reversal`, `Execution.infinite_choice_reversals`, `Execution.joint_transcript_reversal`, `Execution.fixed_joint_transcript_reversal` |
| [First entry in the stack interpreter](PolicyIdentification/Entry.lean) | `Execution.root_entry_step`, `Execution.hit_eq_root_entry`, `Execution.hit_le_budget` |
| [Substitution in the stack interpreter](PolicyIdentification/Command.lean) | `Execution.replace_profile`, `Execution.success_eq`, `Execution.causal_gain_entry` |
| [Gains and causal-choice converse](PolicyIdentification/Policy.lean) | `Routing.causal_gain`, `Routing.evidential_gain`, `Routing.causal_gain_le_evidential_gain`, `Routing.policy_values_eq`, `Routing.weight_eq_of_causal_choices` |
| [Reconstruction from first entries](PolicyIdentification/Replacement.lean) | `Routing.channel_eq_hit_mul_diag`, `Routing.recover_diagonal` |
| [Self-loop erasure and the decision cutoff](PolicyIdentification/SelfLoops.lean) | `SelfLoops.firstHit_erase`, `SelfLoops.root_erase`, `SelfLoops.episode_erase`, `SelfLoops.entry_erase`, `SelfLoops.command_erase`, `SelfLoops.value_erase`, `SelfLoops.choices_iff`, `SelfLoops.identification_iff`, `SelfLoops.diagonal_fiber`, `SelfLoops.raw_not_identified` |
| [Adaptive counterexample](PolicyIdentification/AdaptiveWitness.lean) | `AdaptiveWitness.passive`, `AdaptiveWitness.list_eq`, `AdaptiveWitness.command_terminates`, `AdaptiveWitness.reversal`, `AdaptiveWitness.TwoCalls.passive`, `AdaptiveWitness.TwoCalls.reversal` |

## License

Copyright 2026 Adam Benenson. The project is distributed under the [Apache License, Version 2.0](LICENSE).
