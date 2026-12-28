import PayloadMerge1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t X Y : ZFSet.{u}} {P : InternalForcing M}

def BlockMatch (M b X Y : ZFSet.{u}) :=
  OnPairs M (fun x y u v => Matched M b x u ∧ Matched M b y v) X Y

theorem merged_agrees {p q r s x y : ZFSet.{u}}
    (m : AgreeTiers M p q) (n : AgreeTiers M r s)
    (t : ∀ d u e w, p = pair d u → r = pair e w → x = pair (d ∪ e) (u ∪ w))
    (l : ∀ d u e w, q = pair d u → s = pair e w → y = pair (d ∪ e) (u ∪ w))
    (u : Space M) : AgreeTiers M x y := by
  obtain ⟨R,a,S,d,⟨D,i,rfl⟩,⟨E,j,rfl⟩,e⟩ := m
  obtain ⟨R',a',S',d',⟨D',i',rfl⟩,⟨E',j',rfl⟩,e'⟩ := n
  exact ⟨_,u.union a a',_,u.union d d',⟨_,u.union i i',t _ _ _ _ rfl rfl⟩,
    ⟨_,u.union j j',l _ _ _ _ rfl rfl⟩,fun _ h =>
    (mem_union.mp h).elim (fun w => mem_union.mpr (.inl (e w)))
      (fun w => mem_union.mpr (.inr (e' w)))⟩

include B in
theorem block_merge (v : Levels M l a b c t) (h : IsLocked M c b a P) (p q : P.Conditions)
    (k : BlockMatch M b p.val q.val) : ∃ u : P.Conditions, P.le u p ∧ P.le u q := by
  obtain ⟨x,xm,y,ym,z,zm,w,wm,l,r,d,e⟩ := k
  obtain ⟨_,_,s,f,g,a⟩ := (h.cond _).mp p.property
  obtain ⟨_,_,s',f',g',a'⟩ := (h.cond _).mp q.property
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (l.symm.trans s)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (r.symm.trans s')
  have u := v.steps B
  obtain ⟨i,m,t₁,t₂,t⟩ := merge_rows B u.2.1 f f' d
  obtain ⟨j,n,u₁,u₂,u⟩ := merge_rows B u.1 g g' e
  have im := row_in B.space m
  have jm := row_in B.space n
  have c := (h.cond (pair i j)).mpr ⟨_,_,rfl,m,n,merged_agrees a a' t u B.space⟩
  exact ⟨⟨_,c⟩,(h.order _ _).mpr ⟨_,im,_,jm,_,xm,_,ym,rfl,l,t₁,u₁⟩,
    (h.order _ _).mpr ⟨_,im,_,jm,_,zm,_,wm,rfl,r,t₂,u₂⟩⟩

theorem different_payload {K : ZFSet.{u}} (r : Row M c b K X) (s : Row M c b K Y)
    (m : ¬ Matched M b X Y) :
    ∃ D ∈ M, ∃ R ∈ M, ∃ E ∈ M, ∃ S ∈ M, X = pair D R ∧ Y = pair E S ∧
      ∃ i ∈ D, i ∈ E ∧ ¬ ∀ x ∈ b, pair i x ∈ R ↔ pair i x ∈ S := by
  obtain ⟨D,dm,R,rm,rfl,_⟩ := r
  obtain ⟨E,em,S,sm,rfl,_⟩ := s
  refine ⟨_,dm,_,rm,_,em,_,sm,rfl,rfl,?_⟩
  by_contra z
  exact m ⟨_,dm,_,rm,_,em,_,sm,rfl,rfl,
    fun i u t => Classical.byContradiction (fun j => z ⟨i,u,t,j⟩)⟩

end IU1634.Internal
