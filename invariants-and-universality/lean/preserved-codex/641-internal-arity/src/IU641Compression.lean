import IU641Records
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def Band (M : Model.{u}) (B : M.obj) (i d : N M) :=
  val M B i ≤ d ∧ d < val M B (S i)

def BlockWord (M : Model.{u}) (X B L : M.obj) :=
  (∀ i : N M, i ≤ val M B i ∧ val M B i < val M B (S i)) ∧
  (∀ i : N M, arr M L i ≠ arr M L (S i)) ∧
  (∀ i : N M, ∃ r d, i ≤ r ∧ Band M B i d ∧ Stamp M X r d (arr M L i)) ∧
  ∀ i r d q, Band M B i d → Stamp M X r d q → q = arr M L i

/-- The letters are the actual quotient tags. This removes all ambiguity
from permutations of the three representatives. Only differences of
letters two places apart are used by the payload. -/
def Encoded (M : Model.{u}) (T x : M.obj) :=
  ∃ X B L, ListOf M X T ∧ BlockWord M X B L ∧
    ∀ i, pulse M x i ↔ arr M L i ≠ arr M L (S (S i))

def Meet (M : Model.{u}) (B L C P : M.obj) (i j : N M) :=
  arr M L i = arr M P j ∧ ∃ d, Band M B i d ∧ Band M C j d

theorem bmono {B : M.obj} (h : ∀ i, val M B i < val M B (S i))
    {i j : N M} (e : i ≤ j) : val M B i ≤ val M B j := by
  revert e
  apply D.ind (r:=fun j => i ≤ j → val M B i ≤ val M B j) _ _ _ j
  · fo
  · exact fun z => by rw [anti z (zle _)]; exact refl _
  intro k ih l
  rcases l with rfl|k'
  · exact refl _
  exact ll (ih (ltS.mp k')) (le_of_lt (h k))

theorem band_at {X B L : M.obj} (w : BlockWord M X B L) {d k : N M}
    (low : val M B k ≤ d) : ∃ j, k ≤ j ∧ Band M B j d := by
  obtain ⟨j,a,b⟩ := first_exists (p:=fun i => d < val M B (S i)) (by fo)
    ⟨d,tll (next d) (w.1 (S d)).1⟩
  have mono := @bmono M B (fun i => (w.1 i).2)
  have kj : k ≤ j := (total _ _).elim id fun r =>
    (nlt (ll (mono (Sle.mpr r)) low) a).elim
  refine ⟨j,kj,?_,a⟩
  rcases casesN j with rfl|⟨m,rfl⟩
  · exact ll (mono (zle _)) low
  · exact (total _ _).elim id (fun e => (b _ (next _) e).elim)

def Push (M : Model.{u}) (X Y : M.obj) (k : N M) :=
  ∀ r d q, k ≤ r → Stamp M X r d q → Stamp M Y r d q

theorem meet_step {X B L Y C P : M.obj} {k i j : N M}
    (w : BlockWord M X B L) (v : BlockWord M Y C P)
    (u : Push M X Y k) (t : Push M Y X k)
    (hi : k ≤ i) (hj : k ≤ j) (a : Meet M B L C P i j) :
    Meet M B L C P (S i) (S j) := by
  obtain ⟨e,d,f,g⟩ := a
  obtain ⟨r,x,hx,bx,sx⟩ := w.2.2.1 (S i)
  obtain ⟨s,y,hy,by',sy⟩ := v.2.2.1 (S j)
  have tx := u _ _ _ (ll hi (ll (le_of_lt (next _)) hx)) sx
  have ty := t _ _ _ (ll hj (ll (le_of_lt (next _)) hy)) sy
  rcases total x y with h|h
  · have l : val M C (S j) ≤ x := by
      rcases total (val M C (S j)) x with z|z
      · exact z
      have b := v.2.2.2 j _ _ _ ⟨ll g.1 (ll (le_of_lt f.2) bx.1),z⟩ tx
      exact (w.2.1 i (e.trans b.symm)).elim
    have b : Band M C (S j) x := ⟨l,llt h by'.2⟩
    exact ⟨v.2.2.2 _ _ _ _ b tx,x,bx,b⟩
  · have l : val M B (S i) ≤ y := by
      rcases total (val M B (S i)) y with z|z
      · exact z
      have b := w.2.2.2 i _ _ _ ⟨ll f.1 (ll (le_of_lt g.2) by'.1),z⟩ ty
      exact (v.2.1 j (e.symm.trans b.symm)).elim
    have b : Band M B (S i) y := ⟨l,trans h bx.2⟩
    exact ⟨(w.2.2.2 _ _ _ _ b ty).symm,y,b,by'⟩

theorem align {X B L Y C P T : M.obj}
    (a : ListOf M X T) (b : ListOf M Y T)
    (w : BlockWord M X B L) (v : BlockWord M Y C P) :
    ∃ i j, ∀ n, arr M L (plus i n) = arr M P (plus j n) := by
  obtain ⟨m,u⟩ := a.transfer b
  obtain ⟨p,t⟩ := b.transfer a
  let k := plus m p
  let i := val M C k
  obtain ⟨r,d,l,h,s⟩ := w.2.2.1 i
  obtain ⟨j,hj,g⟩ := band_at v (k:=k) (d:=d) (ll (w.1 i).1 h.1)
  have hi : k ≤ i := (v.1 k).1
  have init : Meet M B L C P i j :=
    ⟨v.2.2.2 j _ _ _ g (u _ _ _ (ll (leP _ _) (ll hi l)) s),d,h,g⟩
  have all (n) : Meet M B L C P (plus i n) (plus j n) := by
    apply D.ind (r:=fun n => Meet M B L C P (plus i n) (plus j n)) _ _ _ n
    · unfold Meet Band arr; fd
    · rwa [p0,p0]
    intro z ih
    rw [ps,ps]
    exact meet_step w v (k:=k) (fun _ _ _ e => u _ _ _ (ll (leP _ _) e))
      (fun _ _ _ e => t _ _ _ (ll (leQ _ _) e)) (ll hi (leP _ _)) (ll hj (leP _ _)) ih
  exact ⟨_,_,fun n => (all n).1⟩

theorem payload_unique {T x y : M.obj} (h : Encoded M T x) (g : Encoded M T y) : E0 M x y := by
  obtain ⟨X,B,L,a,w,d⟩ := h
  obtain ⟨Y,C,P,b,v,e⟩ := g
  obtain ⟨i,j,f⟩ := align a b w v
  apply pulse_descend (a:=i) (b:=j)
  intro k
  have m := f (S (S k))
  simp only [ps] at m
  rw [d _,e _,f k,m]

end IU641.FO
