# When simulation runs identify whether a policy change pays in a copy network

[![Lean CI](https://github.com/abenenson/policy-identification/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/policy-identification/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/policy-identification)](https://github.com/abenenson/policy-identification/releases/latest)

**How many simulation runs does it take to learn whether a policy change pays?**

In simulation-based program equilibrium, a player's program can run another program before returning its own answer. Picture a network of such programs. When invoked, each either returns its own hidden sign, +1 or −1, or calls a neighbor and passes that neighbor's answer back. An observer can start runs at chosen players and sees only the final answers. The calls inside, the hidden signs and the random coins stay invisible. The signs are fixed for an episode, while every run draws fresh coins. The observer wants to know whether installing constant +1 at one player increases the chance of a +1 answer at another by more than the price paid, compared with installing constant −1 for free. Which experiments are enough?

> **Theorem (passive identification).** Let n ≥ 3 labeled players route with nonnegative weights, no self-calls and row sums at most 0 < p < 1, and let the hidden signs be independent and fair. The exact answer laws of all experiments with at most t runs per episode, and at most r of them at any one player, identify the routing if and only if t ≥ 4 and r ≥ 3. Two players need (2, 2). For n ≥ 3, if t < 4 or r < 3, then for every distinct command–outcome pair and every 0 < c < p, two networks give identical permitted answer laws yet strictly prefer opposite commands under both rules: the causal value and the value conditioned on the command player's baseline proposal. This persists across unlimited independently reset episodes, for every capped adaptive schedule, including randomized ones with an independent private seed whose seed-to-transcript-law map is almost everywhere measurable.

[Decision paper](paper/policy-identification.pdf) · [Substitution design paper](paper/substitution-designs.pdf) · [Lean: interpreter identification](PolicyIdentification/Runs.lean#L87) · [Decision reversals](PolicyIdentification/Command.lean#L220) · [Unlimited episodes](PolicyIdentification/Episodes.lean#L198)

![Two directed triangles on players 0, 1 and 2: the forward cycle 0 → 1 → 2 → 0 and the reverse cycle 0 → 2 → 1 → 0](paper/triangles.png)

**Figure.** The two networks behind the lower bound. Each arrow is a call with probability a, and each player stops with probability 1 − a. Below either cutoff, every permitted experiment gives the two orientations identical answer laws. With the command at 0 and the outcome at 1, a root at 1 needs two calls to reach 0 in the forward network and one in the reverse.

- **How four runs work.** Pairs and repeated-label quartets suffice, using O(n³) designs. At installation S, the conditional mean answers satisfy Y = QY + DS, where D is the diagonal matrix of stopping probabilities. Across installations, the coordinates of S are independent fair signs. Capping repeats at three hides every pure fourth moment. The paper recovers those entries by inverse-covariance contraction.
- **Biased signs.** With independent signs of common known mean m, 0 < |m| < 1, the sharp cutoff for n ≥ 3 drops to (3, 2), both for the routing and for each decision at every interior price.
- **Unknown, correlated installations.** When the law of the hidden signs is unknown, a candidate routing fits the (4, 3) data exactly when its possible stopping vectors include every stopping vector occupied with positive probability in the generating network. Full support, or positive mass on the n installations with one negative sign, then identifies it.
- **Adaptive programs.** If programs may adapt their calls, the decision can be hidden from every passive probe design. Lean verifies a terminating three-player example with expected direct-call bound 1/2, and a written construction covers every positive bound.
- **Grounded in executions.** The stack interpreter of [program-equilibrium](https://github.com/abenenson/program-equilibrium) gives each root’s return law. The list experiment runs the roots independently conditional on their shared installation. Adaptive schedules use those laws with fresh independent installations.

## v1.2 — known biases by label

Suppose the hidden signs are independent with known means in (−1, 1), one per label. A fair label has mean zero. The [third paper](paper/heterogeneous-budgets.pdf) gives the full passive routing classification in Table 1. The Lean statements use [`LawAgree`](PolicyIdentification/Hetero.lean#L425) and [`IdentifiesAt`](PolicyIdentification/HeteroPair.lean#L24) in `PolicyIdentification.Hetero`.

- **Four or more labels.** Three or more fair labels require (4, 3). Otherwise the cutoff is (3, 2). Even the joint law of one answer per label can fail to identify the routing. [`identifiesAt_iff_of_three_fair`](PolicyIdentification/HeteroBudget.lean#L77) · [`four_or_more_iff`](PolicyIdentification/RepeatFree.lean#L62) · [`not_identifiesAt_repeat_free`](PolicyIdentification/RepeatFree.lean#L54)
- **Three distinct means.** For (−1/2, −1/4, 1/2) the minimal budget is (2, 1) up to p = 1/6. For 1/6 < p ≤ 3/10, either (2, 2) or (3, 1) suffices and both are minimal. Above 3/10 only (2, 2) is minimal. The two thresholds can coincide for other means. [`three_distinct_iff`](PolicyIdentification/ThreeClassification.lean#L115) · [`pstar_le_pstar2`](PolicyIdentification/ThreeClassification.lean#L99) · [`thresholds_example`](PolicyIdentification/ThreeThreshold.lean#L44)
- **Decisions with repeats.** With at least four labels, an interior price and at least two runs allowed at each label, [`decision_iff`](PolicyIdentification/DecisionLower.lean) characterizes when all fits agree on the decision. The required budget can be smaller than for the routing.

Run [`python3 scripts/check_thresholds.py`](scripts/check_thresholds.py) from the repository root to reproduce the example.

## What if the observer can force programs to return constants?

In each episode the observer can leave the network alone or replace one allowed set of players by constants of its choice. Every call to a replaced player returns its assigned bit. The other installed signs stay fixed throughout the list. Assume n ≥ 2 labeled players, loopless nonnegative routing and row sums at most 0 < p < 1.

**Pricing a specified change.** If the command player can be replaced alone, one run at the outcome under each assignment measures the two causal values, under any installation law. With four or more players and only that replacement available, the causal decision takes (1, 1) while learning the fair-sign routing takes (4, 3). More generally, if each other caller can be left free in some experiment that forces the command player, one run per experiment decides the causal choice. A written converse shows that if any such caller is missing, a law giving all players one shared fair sign can hide opposite strict causal choices at every budget, for each price 0 < c < p. [Causal values](PolicyIdentification/Active/Decision.lean) · [Written converse in the decision paper](paper/policy-identification.pdf)

If every ordered pair has this coverage and the installation laws are unknown, one root identifies the whole routing. The proposal-conditioned choice still needs two distinct roots in the same episode. At every price 0 < c < p, this (2, 1) cutoff is sharp for every distinct command and outcome with positive mass for each proposal. Even when every program stops immediately, two full-support populations can agree on every one-root experiment and strictly prefer opposite commands. [Sharp decision theorem and witness](PolicyIdentification/Active/Proposal.lean)

With independent fair signs, the decision paper gives two exact one-root criteria at each distinct command and outcome and each price 0 < c < p. The causal choice needs coverage from every other caller into the command. The proposal-conditioned choice needs coverage of every ordered pair in the network. The necessity arguments are written proofs.

If only the command player can be replaced, the proposal-conditioned cutoff under unknown laws is (2, 2) at each interior price. A written proof gives two full-support populations and routings whose distinct-root laws agree under every permitted assignment, while a repeated root supplies the missing information. The same cutoff holds whenever the command target is covered from every other caller and the outcome cannot be forced while leaving the command player free. [Written proof](paper/policy-identification.pdf)

**Learning the entire routing.** For independent fair signs the table gives the sharp routing budgets when the only allowed nonempty substitutions are singletons. Each entry is (total runs, runs allowed at any one label).

| Players unavailable for individual replacement | 0 < p ≤ 1/3 | 1/3 < p < 1 |
|---|---:|---:|
| None | (1, 1) | (1, 1) |
| One | (2, 1) | (2, 2) |
| Two | (2, 2) | (2, 2) |
| Three or more | (4, 3) | (4, 3) |

For simultaneous replacements, one run suffices exactly when every ordered pair of distinct labels can be tested by forcing the target while leaving the caller free. Two runs with a repeat suffice exactly when no three players belong to precisely the same allowed sets. Above one third, every design has cutoff (1, 1), (2, 2) or (4, 3). [Single-player ladder](PolicyIdentification/Active/Interpreter.lean) · [Two-run criterion](PolicyIdentification/Active/Decision.lean) · [Sharp one-third boundary](PolicyIdentification/Active/AboveThird.lean)

At p ≤ 1/3, mark each caller whose row is known from one-root experiments because it can be left free while forcing each other target. If a cut leaves just one unknown row free, its distinct-root covariances identify that row. Repeating this step is called peeling. It works for separating designs closed under unions in every finite size, including prefix chains. Two distinct roots also suffice when all missing pairs share a target. For designs closed under taking subsets, the singleton table is exact in every size, counting the players that never occur in a cut. [Peeling theorem](PolicyIdentification/Active/Peeling.lean) · [Union-closed designs](PolicyIdentification/Active/Separating.lean) · [Common target](PolicyIdentification/Active/OneTarget.lean) · [Down-closed classification](PolicyIdentification/Active/DownClosed.lean)

**Every substitution design on two, three or four players is classified.** With independent fair signs, a class of three or more players with identical membership patterns (they belong to the same allowed sets) gives cutoff (4, 3), a largest class of two gives (2, 2), and complete pair coverage gives (1, 1). With distinct patterns and incomplete coverage, the cutoff is (2, 1) at or below one third and (2, 2) above it. On four labels the cuts {0}, {1}, {0, 1, 2} illustrate the last step. Although ordinary peeling stalls, the two singleton experiments supply the cross moments for {0, 1}. The full classification includes every relabeling and optional empty or full cuts. [Classification](PolicyIdentification/Active/FourPlayers.lean) · [Joint-cut identity](PolicyIdentification/Active/PairCut.lean) · [Exact design count](scripts/check_designs.py)

The design paper settles one five-label design by a written union argument. For the cuts {0}, {1}, {0, 2}, {0, 3}, the cutoff is (2, 1) for 0 < p ≤ 1/3. Fixing the assignment at {0} supplies the missing cut {0, 2, 3}. The complete five-player classification remains open. For fair signs and distinct roots, symmetry recovers each odd-length law of length at least three from its shorter sublists. [Five-label example and odd-length proof](paper/substitution-designs.pdf)

The one-run pair condition also works under arbitrary, even different, unknown installation laws. If a pair is uncovered, the law giving every player the same fair sign can conceal a nonzero edge at every budget. This is a worst case over laws. Unknown full-support laws, including correlated ones, already identify the routing from passive (4, 3) data. [Law-free dichotomy](PolicyIdentification/Active/LawFreeInterpreter.lean) · [Full-support recovery](PolicyIdentification/HiddenLaw.lean)

## Papers

**When simulation runs identify whether a policy change pays in a copy network.** Adam Benenson, 2026. [PDF](paper/policy-identification.pdf) · [LaTeX source](paper/policy-identification.tex)

The decision paper covers passive identification, the price of a specified change, and deciding with substitutions. It gives finite-sample bounds for both passive and singleton-substitution experiments.

**Substitution designs for identifying a copy network.** Adam Benenson, 2026. [PDF](paper/substitution-designs.pdf) · [LaTeX source](paper/substitution-designs.tex)

The design paper covers ordered-pair coverage, the one-third boundary, peeling and the classification through four labels.

**Identification budgets and decision rates in copy networks with biased signs.** Adam Benenson, 2026. [PDF](paper/heterogeneous-budgets.pdf) · [LaTeX source](paper/heterogeneous-budgets.tex)

The third paper gives the Lean routing classification and the Lean decision criterion with repeats for four or more labels. Written arguments cover the tied three-label decision problem and the number of fresh episodes needed to price a specified change. Appendix B proves the stability estimate for a fair command with exactly two fair labels. The [interface map](paper/heterogeneous-budgets.tex#L1416) links claims to declarations and marks the written and open cases.

All three papers distinguish Lean theorems from written proofs and index the declarations in the same library. To cite the library, use GitHub’s *Cite this repository* button. The papers can also be cited individually.

```bibtex
@misc{benenson2026policyidentification,
  author       = {Adam Benenson},
  title        = {When simulation runs identify whether a policy change pays in a copy network},
  year         = {2026},
  howpublished = {\url{https://github.com/abenenson/policy-identification}},
  note         = {Paper and Lean formalization, version 1.1.0}
}

@misc{benenson2026substitutiondesigns,
  author       = {Adam Benenson},
  title        = {Substitution designs for identifying a copy network},
  year         = {2026},
  howpublished = {\url{https://github.com/abenenson/policy-identification/blob/main/paper/substitution-designs.pdf}},
  note         = {Companion paper, version 1.1.0}
}

@unpublished{benenson2026heterogeneousbudgets,
  author       = {Adam Benenson},
  title        = {Identification budgets and decision rates in copy networks with biased signs},
  year         = {2026},
  howpublished = {\url{https://github.com/abenenson/policy-identification}},
  note         = {Companion manuscript}
}
```

## Build

With Elan, Bash and Python 3.10 or later installed, run these commands from the repository root.

```sh
lake exe cache get
bash scripts/check.sh
```

The first command fetches the Mathlib build for the pinned Lean 4.36.0 toolchain. The check script builds the library with warnings as errors, audits the declarations listed in [Verify.lean](Verify.lean) and runs the exact-arithmetic examples. The numerical checks compare all triangle observations in the two-per-label pool, reconstruct the causal and evidential thresholds, and complete the fourth diagonals on asymmetric four-player routings and the empty graph. For the larger substitution grids reported in the paper, run `python3 scripts/check_substitutions.py --full`. [Substitution checks](scripts/check_substitutions.py) · [Check script](scripts/check.sh) · [Exact examples](scripts/check_pilot.py)

To use version 1.2.0 from another Lean project, add this dependency to its `lakefile.toml`.

```toml
[[require]]
name = "policy-identification"
git = "https://github.com/abenenson/policy-identification"
rev = "v1.2.0"
```

## The experiment

Fix $n\ge2$ labeled players and $0<p<1$. Let $Q$ be a nonnegative $n\times n$ matrix with zero diagonal and every row sum at most $p$. At the start of an episode install a private sign $S_i$ at each player, independently and uniformly from $\{-1,+1\}$. A fresh invocation of $i$ calls $j$ with probability $Q_{ij}$ and copies the reply. With the remaining probability it returns $S_i$. The signs persist throughout the episode. The probability of making at least $k$ successive calls is at most $p^k$, so each root returns almost surely.

The observer sees the answers at its chosen roots. Subcalls, durations, the installed fallback vector and the programs’ random seeds are hidden. By definition of the experiment, each list position is an independent root execution of the installed profile conditional on the one shared sign installation per episode. Write $Q\sim_{t,r}R$ for agreement on the probability of **every answer sequence of every permitted list**.

For $n\ge3$, the interpreter identification theorem states, for all such $p$ and all nonnegative integer budgets $t,r$,

$$
\bigl[\forall Q,R,\quad Q\sim_{t,r}R \implies Q=R\bigr]
\quad\Longleftrightarrow\quad t\ge4 \text{ and } r\ge3 .
$$

For $n=2$, the right side is $t\ge2$ and $r\ge2$. This classification also holds with rational routing weights. A single directed edge and its reversal have identical singleton laws and the same distinct-label correlation, but repeating a root can distinguish them. [Two-player proof](PolicyIdentification/TwoPlayers.lean)

The observer may pool laws of different lists across installations. To measure a second moment at one label, however, it must run that root twice in the same episode. Saving and rereading an answer gives its square identically one, and moving the second run to a new episode resamples the hidden signs.

## Why four runs suffice

Let $D_{ii}=1-\sum_jQ_{ij}$ with off-diagonal entries zero. At a fixed installation, compile each row to a program that samples one neighbor or stops. The fresh-subcall return law holds under any suspended stack. Its first-step equation gives $B=D+QB$, where $B_{ih}$ is the probability that a root at $i$ stops at $h$. This endpoint law can be read from the interpreter by installing true only at $h$. Row contraction and the positive diagonal of $D$ imply that $B=(I-Q)^{-1}D$ is invertible.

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

Lean gives the maximum off-diagonal evidential benefit in any size, $2p/(1+p)$, attained by two players copying each other at rate $p$. On exactly three players, the paper gives a written classification of expensive choices. For prices from $p(1+2p)/(1+p+p^2)$ up to the maximum (excluded), the sharp cutoff falls to $(4,2)$. For four or more players in this range, the decision paper gives a written proof that $(4,2)$ is necessary. The Lean identification theorem gives sufficiency of $(4,3)$. [Price ceiling](PolicyIdentification/Price.lean) · [Paper](paper/policy-identification.pdf)

**When only the target and outcome can be queried.** If both candidate laws put positive mass on the installation with only the target negative, observing those two labels alone suffices for both command values. Lean proves an upper bound of $2^{n+1}$ runs. The paper proves that even a single causal choice at a specified $0<c<p$ can require $2^{n-2}$ runs for $n\ge3$, with full support on both sides. Under fair independence, the paper’s written bound is $2n$, and even the specified causal choice requires at least $n-1$ runs in the worst case for each fixed $0<c<p<1$. [Two-root theorem](PolicyIdentification/TwoRoots.lean)

**Why all causal choices determine the routing.** Knowing whether the positive command strictly pays for every ordered pair at every rational cost determines $H$ by density. Put $v_i=B_{ii}$. The first-entry factorization is $`B=H\,\mathrm{diag}(v)`$, so $H$ is invertible and $Hv=\mathbf 1$ by the row sums of $B$. Recovering $v=H^{-1}\mathbf 1$ recovers $B$ and then $Q$. For three or more players, the upper identification theorem and the triangle reversals give the sharp cutoff $(4,3)$ for all strict choices at rational costs under either rule separately.

**Evidential gain is at least causal gain.** Lean proves the inequality for every pair and cost under independent fair signs. For independent signs with a common mean $-1<m<1$, the inequality is a written consequence of the gain invariance proved by `Skew.command_gains`. Its path interpretation writes $K=B_j-H_{ji}B_i$ for the stopping masses from $j$ along paths avoiding $i$. The strictness criterion is a written consequence of summing nonnegative terms. The premium $\sum_h K_h B_{ih}$ is positive exactly when some endpoint $h$ has both $K_h>0$ and $B_{ih}>0$. [Gain inequality](PolicyIdentification/Policy.lean)

## Scope

The identification theorems use exact single-episode laws. The independent-reset theorem constructs the infinite law separately. The paper also gives a written finite-sample guarantee. With independent installations per reduced design, an explicit simultaneous uncertainty interval determines each choice whose estimated gain clears its error margin. For a specified distinct pair, fixed size and row budget, interior price $0<c<p$ and independent fair signs, the worst-case episode count scales as the inverse square of the decision margin times $\log(1/\alpha)$ for error probability $0<\alpha\le1/4$. Lean proves that mixing fair installations with an all-positive installation scales every difference in list probabilities by the weight of the fair component. The paper uses this identity in a written proof that no finite number of passive episodes suffices uniformly over unknown full-support laws, even at a fixed positive causal margin. If the command player can be forced alone, the difference of the two observed success frequencies estimates the causal benefit under any installation law. At margin $\epsilon$, at least $2\epsilon^{-2}\log(4/\alpha)$ independent episodes per assignment suffice for error probability at most $\alpha$ (written proof).

**Hidden self-loops (proved in Lean).** Set each diagonal weight $W_{ii}$ to zero and divide the off-diagonal weights and stop probability in its row by $1-W_{ii}$. This preserves endpoint laws, first-entry probabilities and both command values in the stack interpreter. The normalized routing is identifiable at $(4,3)$, and the decision cutoff extends to networks with hidden self-loops. For a normalized row of sum $\sigma_i$, the compatible raw diagonal entries range from zero to $(p-\sigma_i)/(1-\sigma_i)$. Rows with slack can conceal a self-call even under unlimited probing. A program that sometimes calls only itself gives the same answers as immediate return. [Self-loop theorems](PolicyIdentification/SelfLoops.lean)

**Adaptive programs can conceal the decision at every passive budget.** In a terminating three-player example the root laws agree conditional on every installation. One caller compares a fresh reply with a reference and can ask for a second reply. Lean checks these programs at expected direct-call bound $1/2$, which also covers every looser bound. The paper gives a written construction for each $0<p<1$. At cost $7/64$ they require opposite strict commands under both rules. Lean verifies the stack executions, the budget and the substitutions. [Adaptive counterexample](PolicyIdentification/AdaptiveWitness.lean)

A second Lean witness uses only two active labels, one bit of reply state and at most two direct calls on any path. Conditional answer laws agree for every installation. After substitution the two thresholds are $1/4$ and $1/8$ under each rule, so price $3/16$ reverses both choices. [Two-call programs](PolicyIdentification/AdaptiveWitness.lean)

If all players share one fair fallback sign, every passive root returns it for every routing. With a revealed installation and an externally chosen root $i$, the observable $\mathbb E[X S_h\mid i]$ is entry $(i,h)$ of $B\,\mathbb E[SS^\top]$. For independent fair signs it gives $B_{ih}$. With a shared sign every entry is one.

## Using the library

A client can turn agreement on interpreter runs into equality of command values directly.

```lean
import PolicyIdentification

open PolicyIdentification

example {n : ℕ} {p : ℝ} (Q R : PolicyIdentification.Routing (Fin n) p)
    (h : Execution.RunAgree Q R 4 3) : Execution.causal Q = Execution.causal R :=
  (Execution.interpreter_policy_values_eq Q R (by decide) (by decide) h).1
```

With prefix substitutions, the following checked example recovers the routing from two distinct roots. It uses the same import and open namespace as above.

```lean
example {n : ℕ} {p : ℝ} (hn : 2 ≤ n) (hp : 0 < p) (hsmall : p ≤ 1/3)
    (Q R : PolicyIdentification.Routing (Fin n) p)
    (h : Execution.DesignRunAgree (Active.prefixDesign n) Q R 2 1) : Q.weight = R.weight :=
  (Execution.interpreter_prefix_chain hn hp hsmall 2 1).2 ⟨by decide, by decide⟩ Q R h
```

With known biases, agreement at (4, 3) fixes the probability of reaching a specified command label from a given outcome root. The general theorem accepts any budget satisfying `DecisionBudget` with at least two runs allowed at each label (`2 ≤ r`).

```lean
example {n : ℕ} {p : ℝ} (m : Fin n → ℝ) (lo : ∀ k, -1 < m k) (hi : ∀ k, m k < 1)
    (i j : Fin n) (Q R : PolicyIdentification.Routing (Fin n) p)
    (data : Hetero.LawAgree Q R m lo hi 4 3) : Q.hit j i = R.hit j i := by
  apply Hetero.hit_eq_of_decision_budget m lo hi i j 4 3 (by decide) _ Q R data
  unfold Hetero.DecisionBudget
  split_ifs <;> simp
```

Run [`python3 scripts/test_readme.py`](scripts/test_readme.py) to check the local links and compile the examples together.

`Active.Covers 𝒥 caller target` means that some allowed set forces the target and leaves the caller free. `Active.PairCondition 𝒥` requires this for every distinct ordered pair. The abstract predicate for individual substitutions is `Active.SingleAgree`. For individual substitutions, `Execution.singleton_design_iff` converts between the two interpreter agreement predicates, and `Execution.singleton_abstract_iff` does so for the abstract laws.

The protected names `PolicyIdentification.sign` (a Boolean return encoded as ±1) and `PolicyIdentification.Routing` require qualification when the namespace is open. The latter denotes the loopless copy network. The upstream `ProgramEquilibrium.Routing`
allows self-calls, and `SelfLoops.erase` gives its loopless representative.

The abstract `identification_iff` uses `Fin n` to place the triangle witness on the interpreter’s player labels, while its upper bound `weight_eq_of_agree` applies to any finite label type with decidable equality.

## Proofs

The declarations below are grouped by result and source, relative to the `PolicyIdentification` namespace. [Verify.lean](Verify.lean)

| Result and source | Lean declarations |
|---|---|
| [Known-bias routing diagram](PolicyIdentification/RoutingDiagram.lean) | `Hetero.routing_diagram` |
| [Three distinct means](PolicyIdentification/ThreeClassification.lean) and [universal bounds](PolicyIdentification/ThresholdCeilings.lean) | `Hetero.three_distinct_iff`, `Hetero.pstar_le_pstar2`, `Hetero.threshold_ceilings` |
| [Repeat-free obstruction](PolicyIdentification/RepeatFree.lean) | `Hetero.repeat_free_counterexample`, `Hetero.four_or_more_iff` |
| [Decision recovery](PolicyIdentification/DecisionUpper.lean) and [reversals](PolicyIdentification/DecisionLower.lean) | `Hetero.DecisionBudget`, `Hetero.hit_eq_of_decision_budget`, `Hetero.exists_reversal_of_not_decision_budget`, `Hetero.decision_iff` |
| [Sharp cutoff for interpreter runs](PolicyIdentification/Runs.lean) | `Execution.interpreter_identification_iff`, `Execution.interpreter_identification_iff_rational`, `Execution.weight_eq_of_runAgree` |
| [Two-player cutoff](PolicyIdentification/TwoPlayers.lean) | `TwoPlayers.interpreter_identification_iff`, `TwoPlayers.interpreter_identification_iff_rational`, `TwoPlayers.fixed_causal_choice_iff`, `TwoPlayers.evidential_gain_two`, `TwoPlayers.fixed_evidential_choice_iff` |
| [Edge threshold](PolicyIdentification/TwoPlayers.lean) | `Execution.edge_threshold_by_size` |
| [Free choices](PolicyIdentification/Reachability.lean) | `Execution.free_causal_choice_iff`, `Execution.free_evidential_choice_iff` |
| [Evidential ceiling](PolicyIdentification/Price.lean) | `Execution.evidential_ceiling`, `Execution.evidential_ceiling_attained`, `Execution.causal_budget_at_price`, `Execution.evidential_budget_at_price` |
| [Size classification](PolicyIdentification/TwoPlayers.lean) | `Execution.identification_by_size` |
| [Unknown sign law](PolicyIdentification/HiddenLaw.lean) | `HiddenLaw.weight_eq_of_episode`, `HiddenLaw.identification_iff`, `HiddenLaw.fits_iff_vertices`, `HiddenLaw.fits_iff_unlimited`, `HiddenLaw.two_player_recovery`, `HiddenLaw.rareFair_difference`, `HiddenLaw.singleton_recovery`, `HiddenLaw.complete_pair_laws` |
| [Command values under unknown signs](PolicyIdentification/HiddenCommand.lean) | `HiddenLaw.values_of_local_entry`, `HiddenLaw.command_values`, `HiddenLaw.values_of_pairs` |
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
| [Identification of labeled sources](PolicyIdentification/Identification.lean) | `signed_permutation`, `weight_eq_of_agree` |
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
| [Individual replacement experiments](PolicyIdentification/Active/Interpreter.lean) | `Execution.interpreter_ladder`, `Execution.every_target`, `Execution.all_but_one_target`, `Execution.one_target_of_three`, `Execution.one_target_of_many`, `Execution.activeRunAgree_iff` |
| [Simultaneous replacements in the interpreter](PolicyIdentification/Active/DesignInterpreter.lean) | `Execution.interpreter_design_ladder`, `Execution.interpreter_pair_condition`, `Execution.designRunAgree_iff`, `Execution.substitute_profile`, `Execution.substitute_singleton` |
| [Routing cutoffs above one third](PolicyIdentification/Active/AboveThird.lean) | `Execution.interpreter_design_ladder_above_third`, `Active.design_ladder_above_third`, `Active.exists_third_design_witness` |
| [Uncovered pairs with a common caller](PolicyIdentification/Active/OneSource.lean) | `Execution.interpreter_design_one_target`, `Execution.interpreter_design_one_source`, `Active.design_one_source_iff`, `Active.channel_eq_of_one_source` |
| [Pair coverage under different installation laws](PolicyIdentification/Active/AnyLaw.lean) | `Execution.interpreter_pair_condition_any_law`, `Active.weight_eq_of_covered_any_law` |
| [Uniform identification over installation laws](PolicyIdentification/Active/LawFreeInterpreter.lean) | `Execution.interpreter_law_free_iff`, `Execution.interpreter_common_sign` |
| [Individual replacement cutoffs](PolicyIdentification/Active/Ladder.lean) | `Active.ladder`, `Active.ladder_zero`, `Active.ladder_one`, `Active.ladder_two`, `Active.ladder_three`, `Active.exists_third_witness` |
| [Completely separating designs](PolicyIdentification/Active/PairCondition.lean) | `Active.design_ladder`, `Active.pair_condition_iff`, `Active.weight_eq_of_covered` |
| [Lower bounds from indistinguishable players](PolicyIdentification/Active/DesignData.lean) | `Active.design_two`, `Active.design_three`, `Active.weight_eq_of_design` |
| [Uncovered pairs with a common target](PolicyIdentification/Active/OneTarget.lean) | `Active.design_one_target_iff` |
| [Common-sign obstruction](PolicyIdentification/Active/CommonSign.lean) | `Active.law_free_iff`, `Active.exists_common_sign_witness` |
| [Replacing every player individually](PolicyIdentification/Active/Basic.lean) | `Active.weight_eq_of_all` |
| [One unavailable player](PolicyIdentification/Active/OneUntouched.lean) | `Active.weight_eq_of_one`, `Active.channel_eq_of_cross_of_hit` |
| [Two unavailable players](PolicyIdentification/Active/Rigidity.lean) | `Active.weight_eq_of_two`, `Active.channel_eq_of_gram_of_hit` |
| [Equal membership patterns](PolicyIdentification/Active/Designs.lean) | `Active.channel_eq_of_twins` |
| [Prefix designs](PolicyIdentification/Active/Chain.lean) | `Execution.interpreter_three_chain`, `Execution.interpreter_prefix_chain`, `Execution.interpreter_three_design` |
| [Known rows and peeling](PolicyIdentification/Active/Peeling.lean) | `Active.DesignAgree.cut_passive`, `Active.DesignAgree.cut_gram`, `Active.weight_eq_of_one_row`, `Active.DesignAgree.row_eq_of_minimal`, `Active.cut_eq_of_rows`, `Active.Peel.row_eq`, `Active.Peel.notMem_of_twin`, `Active.weight_eq_of_peel`, `Active.design_peel_iff`, `Active.peel_of_one_source`, `Execution.interpreter_design_peel` |
| [Separating and union-closed designs](PolicyIdentification/Active/Separating.lean) | `Active.exists_minimal_below`, `Active.peel_of_isolating`, `Active.weight_eq_of_isolating_design`, `Active.peel_of_union_closed` |
| [Designs closed under subsets](PolicyIdentification/Active/DownClosed.lean) | `Execution.down_closed_classification` |
| [Every design through four labels](PolicyIdentification/Active/FourPlayers.lean) | `Active.weight_eq_of_at_most_four`, `Execution.classification_up_to_four`, `Execution.four_player_classification` |
| [Coverage, decisions and the singleton APIs](PolicyIdentification/Active/Decision.lean) | `Execution.singleton_design_iff`, `Execution.singleton_abstract_iff`, `Execution.singleton_command_value`, `Execution.absorption_contrast`, `Execution.covered_command_gain`, `Execution.covered_command_values`, `Execution.two_repeat_iff`, `Execution.three_player_classification` |
| [Combining singleton cuts](PolicyIdentification/Active/PairCut.lean) | `Active.pair_cut_cross` |
| [Four-label joint-cut example](PolicyIdentification/Active/Union.lean) | `Execution.interpreter_four_design` |
| [Sharp proposal-conditioned choice under unknown laws](PolicyIdentification/Active/Proposal.lean) | `Execution.one_root_proposal_reversal`, `Execution.covered_proposal_choice_iff` |

## License

Copyright 2026 Adam Benenson. The project is distributed under the [Apache License, Version 2.0](LICENSE).
