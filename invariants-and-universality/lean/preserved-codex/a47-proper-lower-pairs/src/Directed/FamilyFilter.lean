import Directed.FamilyAtoms
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Labels
open RR.Internal.Consumer
variable {I K D₀ : M.obj} {v : Γ → M.obj}

def reindex (W : Real M) (f : Fn M) :=
  tape (fun i => bit W (cp (f (lo i)) (hi i)))

theorem column_reindex (W : Real M) (a : Inside f) (i : N M) :
    column (reindex W f) i = column W (f i) := by
  have q : Inside (fun i => bit W (cp (f (lo i)) (hi i))) := by
    apply graph_exists
    let l := Num.norm (V.root M)
    exact bitD (RV.const W) (((FnV.fixed a).call l.lo).cp l.hi)
  apply Real.by_bit
  intro j
  rw [column_bit,column_bit,reindex,q.bit_tape,lo_cp,hi_cp,bit_bool]

theorem Presents.filter (p : Presents I k W) (a : ∀ d, M.mem d K → M.mem d I) :
    ∃ n Y, Presents K n Y := by
  let L := fun i => M.mem (degree (column W i)) K
  have l : LocalPred M L :=
    fun i => (V.degree (columnD (RV.const W) i)).mem (V.const K)
  obtain ⟨o,h,e⟩ := tally_card l k
  have v (i) (u : i < tally L k) : L (val M o i) ∧ val M o i < k :=
    (e _).mpr ⟨_,u,rfl⟩
  refine ⟨tally L k,reindex W (val M o),?_,?_⟩
  · intro i r j s t
    rw [column_reindex W (fnVal M o),column_reindex W (fnVal M o)] at t
    exact h _ _ r s (p.1 _ (v i r).2 _ (v j s).2 t)
  intro d
  constructor
  · intro t
    obtain ⟨j,u,rfl⟩ := (p.2 _).mp (a _ t)
    obtain ⟨i,r,s⟩ := (e j).mp ⟨t,u⟩
    exact ⟨i,r,by rw [column_reindex W (fnVal M o),s]⟩
  rintro ⟨i,r,rfl⟩
  rw [column_reindex W (fnVal M o)]
  exact (v i r).1

/-- Correct, duplicate-free representatives of the remaining degrees. -/
def Residual (I K : M.obj) (k : N M) (W : Real M) :=
  ∃ U : M.obj, Presents U k W ∧ ∀ d, M.mem d U ↔ M.mem d I ∧ ¬ M.mem d K

theorem residualD (g : IU823FO.V A v) (K : M.obj) (a : Num A p) (b : RV A x) :
    D A (fun w => Residual (v w) K (p w) (x w)) := by
  apply D.ex
  apply D.and (presentsD (V.last A) a.up b.up)
  apply D.all
  let r := V.last A.up
  exact (r.mem (V.last A).up).iff ((r.mem g.up.up).and (r.mem (V.const K)).neg)

theorem residual_exists (p : Presents I k W) (K : M.obj) :
    ∃ n Y, Residual I K n Y := by
  obtain ⟨o,s⟩ := sep I ((V.root M).mem (V.const K)).neg
  obtain ⟨n,Y,h⟩ := p.filter (K:=o) (fun d v => ((s d).mp v).1)
  exact ⟨n,Y,_,h,s⟩

theorem Residual.mem (p : Residual I K k W) (d : M.obj) :
    M.mem d I ∧ ¬ M.mem d K ↔ ∃ i, i < k ∧ degree (column W i) = d := by
  obtain ⟨_,l,e⟩ := p
  exact (e d).symm.trans (l.2 d)

theorem Residual.inj (p : Residual I K k W) (a : i < k) (b : j < k)
    (e : degree (column W i) = degree (column W j)) : i = j :=
  p.choose_spec.1.1 _ a _ b e

end Labels

end Directed
