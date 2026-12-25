import IUGregoryActualBoundedRunChart
import IUGregoryActualPairPacketProjection
import IUGregoryRawInternalUnionStock
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u
namespace InvariantsUniversality.GregoryFragment

namespace DeltaFormula

def rawRunProofPacketF {n : ℕ} (q : DeltaFormula 6) (par i out cert : Fin n) :
    DeltaFormula n :=
  bindActualPair cert (fun up bank rows =>
    (rawRunChart q (up par) bank rows).and (rawRunValue rows (up i) (up out)))

theorem realize_rawRunProofPacketF {D : Type u} (R : D→D→Prop)
    {n : ℕ} (q : DeltaFormula 6) (par i out cert : Fin n) (t : Fin n→D) :
    (rawRunProofPacketF q par i out cert).realize R t ↔
      ∃ bank rows, ModelsSetPair R (t cert) bank rows ∧ RawRunChart R q (t par) bank rows ∧
        RawRunValue R rows (t i) (t out) := by
  unfold rawRunProofPacketF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  intro sg b sr g
  simp [DeltaFormula.realize,realize_rawRunChart,realize_rawRunValue]

/-- The first coordinate of each collected witness is a chart
packet. The output itself is its second coordinate, avoiding any
need to select a unique successful physical result. -/
def rawRunSomeProofF (q : DeltaFormula 6) : DeltaFormula 3 :=
  bindActualPair 2 (fun up cert out=>rawRunProofPacketF q (up 0) (up 1) out cert)

theorem realize_rawRunSomeProofF {D : Type u} (R : D→D→Prop) (q : DeltaFormula 6)
    (par key evidence : D) :
    (rawRunSomeProofF q).realize R ![par,key,evidence] ↔
      ∃ cert out, ModelsSetPair R evidence cert out ∧
        ∃ bank rows, ModelsSetPair R cert bank rows ∧
          RawRunChart R q par bank rows ∧ RawRunValue R rows key out := by
  unfold rawRunSomeProofF
  refine realize_bindActualPair_of_exactRead R _ _ _ _ ?_
  · intro sg cert sr out
    simp [realize_rawRunProofPacketF]

end DeltaFormula

/-- Assemble the children of one physical recursive node. For each
old child we ask only for its own actual bounded run packet.
Bounded strong collection of packets, exact projection and union
give a single actual usable proof bank and a single actual certified
row object, with no externally chosen graph.

Irrelevant input keys that appear inside a genuine sub-run are allowed
in the overall chart. The returned dependency graph consists only
of chart rows over the one actual child set and has every child
as an argument. -/
theorem actual_collect_child_run_chart {D : Type u} (R : D→D→Prop)
    (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (q : DeltaFormula 6) (par children : D)
    (available : ∀ x,R x children→
      ∃ out cert bank rows, ModelsSetPair R cert bank rows ∧
        RawRunChart R q par bank rows ∧ RawRunValue R rows x out)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) :
    ∃ bank rows dep, RawRunChart R q par bank rows ∧
      RawRunGraphOn R children dep ∧ (∀ i,R i dep→R i rows) := by
  let pred := DeltaFormula.rawRunSomeProofF q
  have evRead (x ev : D) :
      pred.realize R (Fin.append (![par] : Fin 1→D) ![x,ev]) ↔
      ∃ cert out, ModelsSetPair R ev cert out ∧
        ∃ b g,ModelsSetPair R cert b g ∧ RawRunChart R q par b g ∧ RawRunValue R g x out := by
    have e : Fin.append (![par] : Fin 1→D) ![x,ev] = ![par,x,ev] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact DeltaFormula.realize_rawRunSomeProofF R q par x ev
  have covered (x : D) (hx : R x children) :
      ∃ ev,pred.realize R (Fin.append (![par] : Fin 1→D) ![x,ev]) := by
    obtain ⟨out,cert,b,g,hPair,hChart,hValue⟩ := available x hx
    obtain ⟨ev,hev⟩ := pair cert out
    exact ⟨ev,(evRead x ev).mpr ⟨cert,out,hev,b,g,hPair,hChart,hValue⟩⟩
  obtain ⟨pool,hCover,hNoJunk⟩ :=
    collects_strongly_bounded_tuple_of_collection_and_separation R coll sep
      1 pred ![par] children covered
  obtain ⟨certs,hCerts⟩ := actual_pair_first_projection_of_separation R sep union pool
  obtain ⟨banks,hBanks⟩ := actual_pair_first_projection_of_separation R sep union certs
  obtain ⟨charts,hCharts⟩ := actual_pair_second_projection_of_separation R sep union certs
  obtain ⟨bank,hBank⟩ := union banks
  obtain ⟨rows,hRows⟩ := union charts
  have soundCert (c : D) (hc : R c certs) :
      ∃ b g,ModelsSetPair R c b g ∧ RawRunChart R q par b g := by
    obtain ⟨ev,he,out,hp⟩ := (hCerts c).mp hc
    obtain ⟨x,_,hv⟩ := hNoJunk ev he
    obtain ⟨c',out',hp',b,g,hbg,hG,_⟩ := (evRead x ev).mp hv
    obtain ⟨eq,_⟩ := hp.components_unique hp'
    exact ⟨b,g,eq.symm ▸ hbg,hG⟩
  have liftRows (g : D) (hg : R g charts) (i : D) (hi : R i g) : R i rows :=
    (hRows i).mpr ⟨g,hg,hi⟩
  have mergedChart : RawRunChart R q par bank rows := by
    intro i hi
    obtain ⟨g,hg,hir⟩ := (hRows i).mp hi
    obtain ⟨c,hc,b,hPair⟩ := (hCharts g).mp hg
    obtain ⟨b',g',hPair',hg'⟩ := soundCert c hc
    obtain ⟨eb,eg⟩ := hPair.components_unique hPair'
    have oldChart : RawRunChart R q par b g := eb.symm ▸ eg.symm ▸ hg'
    have hb : R b banks := (hBanks b).mpr ⟨c,hc,g,hPair⟩
    obtain ⟨x,y,hxy,hv⟩ := oldChart i hir
    exact ⟨x,y,hxy,hv.mono (fun w hw=>(hBank w).mpr ⟨b,hb,hw⟩) (liftRows g hg)⟩
  let rowF : DeltaFormula 2 := DeltaFormula.rawRunRowOver 0 1
  obtain ⟨dep,hDep⟩ := sep 1 rowF ![children] rows
  have depExact (i : D) : R i dep ↔ R i rows ∧
      ∃ x y,R x children ∧ ModelsSetPair R i x y := by
    refine (hDep i).trans (and_congr_right' ?_)
    simpa [rowF] using
      DeltaFormula.realize_rawRunRowOver R (0:Fin 2) 1 (Fin.snoc (![children] : Fin 1→D) i)
  refine ⟨bank,rows,dep,mergedChart,⟨?_,?_⟩,fun i hi=>((depExact i).mp hi).1⟩
  · intro i hi
    exact ((depExact i).mp hi).2
  · intro x hx
    obtain ⟨ev,he,hpred⟩ := hCover x hx
    obtain ⟨cert,out,hEv,b,g,hCert,_,i,hi,hI⟩ := (evRead x ev).mp hpred
    have hc : R cert certs := (hCerts cert).mpr ⟨ev,he,out,hEv⟩
    have hg : R g charts := (hCharts g).mpr ⟨cert,hc,b,hCert⟩
    exact ⟨out,i,(depExact i).mpr ⟨liftRows g hg i hi,x,out,hx,hI⟩,hI⟩

/-- Add the parent row to the actual merged proof chart. Its local
branch reads the actual dependency graph just constructed. The
other rows remain certified by monotonicity, not reflection from
an external syntax traversal. -/
theorem actual_append_run_parent {D : Type u} (R : D→D→Prop)
    (insert : HasInternalInsert R)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b) (q : DeltaFormula 6)
    (par x y bank rows children dep w : D)
    (chart : RawRunChart R q par bank rows)
    (depGraph : RawRunGraphOn R children dep) (depSubset : ∀ i,R i dep→R i rows)
    (localRead : q.realize R ![par,x,children,dep,y,w]) :
    ∃ packet b g, ModelsSetPair R packet b g ∧ RawRunChart R q par b g ∧ RawRunValue R g x y := by
  obtain ⟨r,hr⟩ := pair x y
  obtain ⟨g,hg⟩ := insert r rows
  obtain ⟨b₁,h₁⟩ := insert children bank
  obtain ⟨b₂,h₂⟩ := insert dep b₁
  obtain ⟨b,hb⟩ := insert w b₂
  obtain ⟨packet,hPacket⟩ := pair b g
  have growRows (i : D) (hi : R i rows) : R i g := (hg i).mpr (Or.inr hi)
  have growBank (i : D) (hi : R i bank) : R i b :=
    (hb i).mpr (Or.inr ((h₂ i).mpr (Or.inr ((h₁ i).mpr (Or.inr hi)))))
  have root : RawRunCertified R q par b g x y :=
    ⟨children,(hb children).mpr (Or.inr ((h₂ children).mpr (Or.inr ((h₁ children).mpr (Or.inl rfl))))),
      dep,(hb dep).mpr (Or.inr ((h₂ dep).mpr (Or.inl rfl))),w,(hb w).mpr (Or.inl rfl),
      ⟨depGraph,fun i hi=>growRows i (depSubset i hi)⟩,localRead⟩
  refine ⟨packet,b,g,hPacket,?_,r,(hg r).mpr (Or.inl rfl),hr⟩
  intro i hi
  rcases (hg i).mp hi with e|old
  · exact ⟨x,y,e.symm ▸ hr,root⟩
  · obtain ⟨z,out,hp,h⟩ := chart i old
    exact ⟨z,out,hp,h.mono growBank growRows⟩

/-- Coverage of an actual dependency graph cannot smuggle in any
spurious input key. Exact physical pair component uniqueness is
enough; no extensionality of the ambient raw domain is needed. -/
theorem RawRunGraphOn.argument_of_value {D : Type u} {R : D→D→Prop}
    {domain graph x y : D} (graphOver : RawRunGraphOn R domain graph)
    (v : RawRunValue R graph x y) : R x domain := by
  obtain ⟨i,hi,h⟩ := v
  obtain ⟨a,b,ha,hab⟩ := graphOver.1 i hi
  exact (h.components_unique hab).1.symm ▸ ha

/-- A real closed run chart is sound on all accessible actual
input keys. Accessibility is only required at the queried key.
The chart may have irrelevant rows, but every dependency consulted
by its local checker must be a strictly smaller key. -/
theorem actual_bounded_run_sound_of_accessible_keys {D : Type u}
    (R : D→D→Prop) (q : DeltaFormula 6) (par : D) (down outputOK : D→D→Prop)
    (localDomain : ∀ x c g y w, q.realize R ![par,x,c,g,y,w] →
      ∀ z,R z c→down z x)
    (localSound : ∀ x c g y w, q.realize R ![par,x,c,g,y,w] →
      RawRunGraphOn R c g →
      (∀ z v,RawRunValue R g z v → outputOK z v) → outputOK x y)
    {x : D} (acc : Acc down x) :
    ∀ bank rows,RawRunChart R q par bank rows→∀ y,RawRunValue R rows x y → outputOK x y := by
  induction acc with
  | intro x _ ih =>
    intro bank rows chart y value
    obtain ⟨c,_,g,_,w,_,⟨over,subset⟩,hQ⟩ := chart.step value
    apply localSound x c g y w hQ over
    intro z v hv
    have smaller : down z x := localDomain x c g y w hQ z (over.argument_of_value hv)
    obtain ⟨i,hi,hPair⟩ := hv
    exact ih z smaller bank rows chart v ⟨i,subset i hi,hPair⟩

/-- The admissible chart induction can be restricted to actual typed
input keys. Good keys are only a semantic induction invariant; the
collected evidence and local instruction remain literal bounded
predicates on raw objects. -/
theorem actual_bounded_run_exists_of_accessible_good_keys {D : Type u}
    (R : D→D→Prop) (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (insert : HasInternalInsert R)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (q : DeltaFormula 6) (par : D) (down : D→D→Prop) (good : D→Prop)
    (goodBelow : ∀ x z,good x→down z x→good z)
    (childSet : ∀ x,Acc down x→good x→∃ children,∀ z,R z children ↔ down z x)
    (localStep : ∀ x,Acc down x→good x→∀ children,
      (∀ z,R z children ↔ down z x) →
      ∀ bank rows dep,RawRunChart R q par bank rows→
        RawRunGraphOn R children dep→(∀ i,R i dep→R i rows)→
          ∃ y w,q.realize R ![par,x,children,dep,y,w])
    {x : D} (acc : Acc down x) (goodX : good x) :
    ∃ y packet bank rows,ModelsSetPair R packet bank rows ∧
      RawRunChart R q par bank rows ∧ RawRunValue R rows x y := by
  revert goodX
  induction acc with
  | intro x childAcc ih =>
    intro gx
    have ac : Acc down x := .intro x childAcc
    obtain ⟨children,hChildren⟩ := childSet x ac gx
    have ready (z : D) (hz : R z children) :
        ∃ y cert bank rows,ModelsSetPair R cert bank rows ∧
          RawRunChart R q par bank rows ∧ RawRunValue R rows z y := by
      have dz := (hChildren z).mp hz
      exact ih z dz (goodBelow x z gx dz)
    obtain ⟨bank,rows,dep,hChart,hGraph,hSubset⟩ :=
      actual_collect_child_run_chart R coll sep union q par children ready pair
    obtain ⟨y,w,hQ⟩ := localStep x ac gx children hChildren bank rows dep hChart hGraph hSubset
    obtain ⟨packet,b,g,hP,hG,hV⟩ :=
      actual_append_run_parent R insert pair q par x y bank rows children dep w hChart hGraph hSubset hQ
    exact ⟨y,packet,b,g,hP,hG,hV⟩

/-- Build a whole actual run certificate by accessibility recursion.
The induction hypothesis returns admissible objects; bounded strong
collection brings those objects into one usable actual child
chart. Explicitly deriving the actual child-key set and the local
bounded instruction at each node is the operation-specific input,
not an assumed whole-run callback. -/
theorem actual_bounded_run_exists_of_accessible_keys {D : Type u}
    (R : D→D→Prop) (coll : CollectsBoundedOverTuple R) (sep : SeparatesBoundedPredicates R)
    (union : HasInternalUnion R) (insert : HasInternalInsert R)
    (pair : ∀ a b,∃ p,ModelsSetPair R p a b)
    (q : DeltaFormula 6) (par : D) (down : D→D→Prop)
    (childSet : ∀ x,Acc down x→∃ children,∀ z,R z children ↔ down z x)
    (localStep : ∀ x,Acc down x→∀ children,
      (∀ z,R z children ↔ down z x) →
      ∀ bank rows dep,RawRunChart R q par bank rows→
        RawRunGraphOn R children dep→(∀ i,R i dep→R i rows)→
          ∃ y w,q.realize R ![par,x,children,dep,y,w])
    {x : D} (acc : Acc down x) :
    ∃ y packet bank rows,ModelsSetPair R packet bank rows ∧
      RawRunChart R q par bank rows ∧ RawRunValue R rows x y := by
  exact actual_bounded_run_exists_of_accessible_good_keys R coll sep union insert pair
    q par down (fun _=>True) (fun _ _ _ _=>trivial)
    (fun z az _=>childSet z az)
    (fun z az _=>localStep z az) acc trivial

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.actual_collect_child_run_chart
#print axioms InvariantsUniversality.GregoryFragment.actual_append_run_parent

#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_run_sound_of_accessible_keys
#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_run_exists_of_accessible_keys

#print axioms InvariantsUniversality.GregoryFragment.actual_bounded_run_exists_of_accessible_good_keys
