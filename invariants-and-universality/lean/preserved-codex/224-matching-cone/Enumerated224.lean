import Weights224
import IU222RealSections
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open IU222FO.Dyadic

variable {l b : Fn M}
def word (b : Fn M) (i : N M) := tape (fun j => b (cp i j))

theorem wordD (h : Inside b) {i : Γ → N M} (a : Num A i) :
    RV A (fun t => word b (i t)) :=
  FnV.tape ((FnV.fixed h).call (a.up.cp (Num.norm (V.last _))))

def firstRows (l b : Fn M) (m : N M) (x : Real M) :=
  ∃ i, i < m ∧ Agree x (word b i) (l i)

theorem firstD (p : Inside l) (q : Inside b) : ChoiceDef M (firstRows l b) := by
  intro Γ A j x a r
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt a.up).and (agreeD r.up (wordD q i) ((FnV.fixed p).call i))

theorem firstBound (p : Inside l) (q : Inside b) (k m L : N M)
    (h : ∀ i, i < m → l i ≤ L) :
    stretch (size (firstRows l b m) L) k ≤ IU863.cost l k m L := by
  have d : ChoiceDef M (firstRows l b) := firstD p q
  have reg (n) : Region M (firstRows l b n) := fun x => d (Num.const _) x
  apply D.ind (r:=fun j => (∀ i, i < j → l i ≤ L) →
    stretch (size (firstRows l b j) L) k ≤ IU863.cost l k j L) _ _ _ m h
  · apply D.imp
    · obtain ⟨_,rfl⟩ := p.repr; fd
    let n := Num.norm (V.root M)
    exact (stretchD (sized d n (Num.const _)) (Num.const _)).le (costD p _ _ n)
  · intro _
    have z : size (firstRows l b 0) L = 0 :=
      (Card.zero (P:=slice (firstRows l b 0) L) (fun _ ⟨_,_,i,w,_⟩ => lt0 i w)).value
    rw [z,zero_stretch]; exact zle _
  intro i ih v
  have t := unionSize (reg i) (Q:=fun x => Agree x (word b i) (l i))
    (fun x => agreeD x (RV.const _) (Num.const _)) (reg (S i)) L (by
      rintro x ⟨j,hj,e⟩
      rcases ltS.mp hj with rfl|a
      · exact .inr e
      exact .inl ⟨j,a,e⟩)
  apply ll (stretch_mono k t)
  rw [stretch_add,pieceCount _ (v i (next _)),IU863.cost_step p]
  exact monoL _ (ih (fun j e => v j (trans e (next _))))

theorem toThin {P : Real M → Prop} (a : IU863.AE P) :
    Vanishes (fun x => ¬P x) := by
  intro k
  obtain ⟨l,b,p,q,c,e⟩ := a k
  let F := fun n x => ∃ i, i < n ∧ l i ≤ n ∧ Agree x (word b i) (l i)
  have d : ChoiceDef M F := by
    intro Γ A j x h r
    apply D.exN
    let i := Num.norm (V.last A)
    let s := (FnV.fixed p).call i
    exact (i.lt h.up).and ((s.le h.up).and (agreeD r.up (wordD q i) s))
  have t (n) : Local n (F n) := by
    rintro x y h ⟨i,r,u,v⟩
    exact ⟨i,r,u,fun j w => (h _ (tll w u)).symm.trans (v j w)⟩
  have cap (n) : stretch (size (F n) n) k ≤ pow n := by
    obtain ⟨z,u⟩ := finite_bound p n
    have l₀ : ∀ i, i < n → l i ≤ plus n z := fun i r => ll (u i r) (leQ _ _)
    have r : Region M (F n) := fun x => d (Num.const _) x
    have v := size_mono r (Q:=firstRows l b n)
      (fun x => firstD p q (Num.const _) x) (plus n z)
      (fun _ ⟨i,h,_,w⟩ => ⟨i,h,w⟩)
    have j := ll (stretch_mono k v) (ll (firstBound p q k n _ l₀) (c n _ l₀))
    change _ ≤ pow (plus n z) at j
    rw [size_scale r (t n),stretch_swap,pow,stretch_assoc] at j
    exact cancel_stretch j
  apply (increasing_thin d t (fun _ _ h _ ⟨i,r,u,v⟩ => ⟨i,tll r h,ll u h,v⟩) k cap).sub
  intro x hx
  obtain ⟨i,r⟩ := e _ hx
  have g : Inside (fun j => b (cp i j)) :=
    graph_exists ((FnV.fixed q).call ((Num.const i).cp (Num.norm (V.root _))))
  exact ⟨plus (S i) (l i),i,tll (next _) (leP _ _),leQ _ _,
    fun j h => (r _ h).trans (g.bit_tape j).symm⟩

end Joined224
