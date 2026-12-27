import IU1636TernaryTensor
import Lean.Util.CollectAxioms
open Lean IU.Model1636 IU.Model1636.Hosts IU.Model1636.Hosts.Ternary
#check @Steps.successive
#check @Hosts.successive_cases
#check @Binary.successive_bounded
#check @Binary.size_gate
#check @Binary.no_unrestricted
#print Steps.ModelData
#print Steps.NamedDecoder
#print Binary.Model
#print IU1645.GroupName.exponent
#print IU1645.GroupName.embedsBy
#print IU1645.TensorName
#print IU1645.TensorName.Laws
#print IU1645.TensorName.embeds
#print IU1645.Problem.Exact
#print K
#print Elementary
#print D
#print W
#print Y
#print Section.fresh
#print Section.Reads
#print Guest
#print Bounded
#print host
#print form
#print column
#print Ternary.Chart.Represents
#print Ternary.Chart.Atlas
#print Ternary.Chart.Presentation
#print tensorsThree
#print boundedProblem
#print Ternary.Model
#check @Section.decompose
#check @Section.Reads.unique
#check @Section.assignment
#check @Section.embedding
#check @independent_labels
#check @independent_colors
#check @host_laws
#check @universal
#check @Chart.cover
#check @Chart.realize
#check @Chart.Represents.coefficients
#check @Chart.van_exact
#check @Chart.tensor_real
#check @Chart.pieces_cover
#check @Chart.piece_correct
#check @Chart.presentation
#check @bounded_embeddings
#check @exact_bounded
#check @one_exact
#check @separate
#check @interpret
#check @successive_ternary
#print axioms Section.decompose
#print axioms Section.Reads.unique
#print axioms Section.assignment
#print axioms Section.embedding
#print axioms independent_colors
#print axioms universal
#print axioms Chart.presentation
#print axioms bounded_embeddings
#print axioms exact_bounded
#print axioms one_exact
#print axioms separate
#print axioms interpret
#print axioms successive_ternary

run_cmd do
  let names := #[`TernarySections1636,
    `TernaryBasis1636,
    `TernaryEmbedding1636,
    `TernaryInputs1636,
    `TernaryDigits1636,
    `TernaryStreams1636,
    `TernaryOutput1636,
    `TernaryColumns1636,
    `TernaryHost1636,
    `TernaryAxes1636,
    `TernaryUniversal1636,
    `TernaryChartCover1636,
    `TernaryChartUnique1636,
    `TernaryBalance1636,
    `TernaryAddition1636,
    `TernaryBorel1636,
    `TernaryMap1636,
    `TernaryPresentation1636,
    `TernaryBound1636,
    `IU1636TernaryTensor]
  let env ← getEnv
  let mut files : Nat := 0
  let mut consts : Nat := 0
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless names.contains m do continue
    files := files + 1
    if d.constNames.isEmpty then throwError "Empty module {m}"
    for c in d.constNames.qsort Name.lt do
      unless env.contains c do throwError "No declaration for {c}"
      let axs ← collectAxioms c
      IO.println s!"{m}\t{c}\t{axs}"
      for a in axs do
        unless allowed.contains a do throwError "Unexpected axiom {a} in {c}"
      consts := consts + 1
  unless files == names.size do throwError "Wrong module count {files}"
  IO.println s!"Checked {consts} declarations in {files} new modules."
