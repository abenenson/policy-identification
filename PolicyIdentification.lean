module

public import PolicyIdentification.Routing
public import PolicyIdentification.Probe
public import PolicyIdentification.Moments
public import PolicyIdentification.Completion
public import PolicyIdentification.SliceBounds
public import PolicyIdentification.Identification
public import PolicyIdentification.Histogram
public import PolicyIdentification.Triangle
public import PolicyIdentification.Boundary
public import PolicyIdentification.Adaptive
public import PolicyIdentification.Replacement
public import PolicyIdentification.Policy
public import PolicyIdentification.Reversal
public import PolicyIdentification.Compile
public import PolicyIdentification.Entry
public import PolicyIdentification.Runs
public import PolicyIdentification.Command
public import PolicyIdentification.Episodes
public import PolicyIdentification.SelfLoops
public import PolicyIdentification.TwoPlayers
public import PolicyIdentification.Reduced
public import PolicyIdentification.HiddenLaw
public import PolicyIdentification.HiddenCommand
public import PolicyIdentification.TwoRoots
public import PolicyIdentification.Excitation
public import PolicyIdentification.Skew
public import PolicyIdentification.Hetero
public import PolicyIdentification.HeteroBoundary
public import PolicyIdentification.TwoRun
public import PolicyIdentification.TwoRunFailure
public import PolicyIdentification.HeteroPair
public import PolicyIdentification.HeteroThree
public import PolicyIdentification.HeteroFour
public import PolicyIdentification.HeteroBudget
public import PolicyIdentification.IsolatedBlocks
public import PolicyIdentification.SquareFree
public import PolicyIdentification.FourLabels
public import PolicyIdentification.FourDifference
public import PolicyIdentification.FourDirection
public import PolicyIdentification.FourBase
public import PolicyIdentification.FourVelocity
public import PolicyIdentification.FourSystem
public import PolicyIdentification.ImplicitZero
public import PolicyIdentification.FourSmooth
public import PolicyIdentification.ChannelRays
public import PolicyIdentification.FourFeasibility
public import PolicyIdentification.FourCollision
public import PolicyIdentification.RepeatFree
public import PolicyIdentification.ThreeClassification
public import PolicyIdentification.RoutingDiagram
public import PolicyIdentification.DecisionUpper
public import PolicyIdentification.DecisionLower
public import PolicyIdentification.ThresholdCeilings
public import PolicyIdentification.ThreeConstruction
public import PolicyIdentification.ThreeEndpoint
public import PolicyIdentification.ThreeThreshold
public import PolicyIdentification.ThreeRow
public import PolicyIdentification.ThreeRun
public import PolicyIdentification.ChannelMidpoint
public import PolicyIdentification.Reachability
public import PolicyIdentification.Price
public import PolicyIdentification.AdaptiveWitness
public import PolicyIdentification.Active.DownClosed
public import PolicyIdentification.Active.Proposal
public import PolicyIdentification.Active.Union

/-! # Policy identification from passive and substituted root runs

`PolicyIdentification.Routing` is loopless. `Execution.routing` embeds it into
`ProgramEquilibrium.Routing`, which permits self-calls; `SelfLoops.erase` normalizes
in the opposite direction. `Execution.RunAgree` compares laws of installed programs.
`Execution.DesignRunAgree` also compares runs after a permitted set of constant substitutions.
`Q.hit j i` measures entry from j into i, while `Execution.causal Q i j` prices a
change at i with success measured at j.
-/
