import B2NoColumnGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {κ δ i j n m J E G d e w z : V.obj}

def allSignedProjections (V : ZFCModel.{0}) :=
  ∀ R, originalSign V R → ∀ O : IU11121.Forcing.Order V.toSets, ∀ M : Presentation O,
    ∃ ξ P Q, projectionWitness M R ξ P Q

theorem internalColumns.signed [Countable V.obj] (h : internalColumns V) :
    allSignedProjections V :=
  fun _ s _ M => s.column_projections h M

theorem sizeKappaGood.signed_rank (u : sizeKappaGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ internalColumns W ∧ allSignedProjections W ∧
      ∃ ε, Woodin W ε ∧ testedRun W ε := by
  obtain ⟨δ',κ',w',d',a',u'⟩ := u.countable_hull w d a
  obtain ⟨H,v⟩ := levels.exists_of_ordinal a'.1.1
  let W := rankModel a' v
  let ε : W.obj := ⟨δ',v.ordinals a'.1.1 (at_top _ _) _ d'⟩
  have : Countable (Cross.hull V).obj := Cross.small_hull V
  have ij : Function.Injective (fun x : W.obj => x.val) := Subtype.val_injective
  have c : Countable W.obj := ij.countable
  have h := u'.rank_columns a' v
  have z := woodin_in_actual_rank a' v d' w'
  refine ⟨W,c,h,h.signed,ε,z,actualRun.tested ?_⟩
  obtain ⟨G,r,l,k,P,L,T,D,φ,ψ,sys,q,G',g,p,j,m,t,f,_⟩ := prepared_run z h.tails
  let M := Cross.graph sys.iter.orderOn
  have : Countable (Ext r).obj := extension_countable (pres W) r
  exact ⟨G,r,l,k,P,L,T,D,φ,ψ,sys,q,G',g,p,j,woodinCapacity p j,m,t,f,
    actualAlphabet.make p,actual_outcome sys l M g k f _⟩

end IU13B2.Dyadic.InternalTree.Loom
