import IU882RaySchedule
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}


variable {first : Prop} {B U V W r t f g h : Fn M} {L s j : N M}

theorem initMatch (e : lo (B 0) = L) (a : lo (x 0) < L) :
    matchOn L s j (x 0) (B 0) :=
  ⟨.inr (by rwa [e]),fun _ b c => (nlt b (by rwa [e] at c)).elim⟩

theorem runs_match (d : Inside B) (a : Inside U) (b : Inside V) (c : Inside W)
    (a₀ : lo (U 0) < L) (b₀ : lo (V 0) < L) (c₀ : lo (W 0) < L)
    (d₀ : lo (B 0) = L)
    (k : ∀ i, B (S i) = shift (two M) (shift 1 (shift 0 B x) y) z i)
    (l : ∀ i, U (S i) = hop s (U i) 0 (B i) (hi (x (S i))))
    (m : ∀ i, V (S i) = hop s (V i) 1 (shift 0 B x i) (hi (y (S i))))
    (o : ∀ i, W (S i) = hop s (W i) (two M) (shift 1 (shift 0 B x) y i) (hi (z (S i))))
    (n : N M) : Triple L s (U n) (V n) (W n) (B n) := by
  apply D.ind (r:=fun i => Triple L s (U i) (V i) (W i) (B i)) _ _ _ n
  · obtain ⟨_,e⟩ := d.repr
    obtain ⟨_,p⟩ := a.repr
    obtain ⟨_,q⟩ := b.repr
    obtain ⟨_,r⟩ := c.repr
    unfold Triple; rw [e,p,q,r]
    repeat' first | with_reducible apply dMatch | fo7
  · exact ⟨initMatch d₀ a₀,by rwa [d₀],initMatch d₀ b₀,initMatch d₀ c₀⟩
  · intro i e
    rw [k,l,m,o]
    exact together e _ _ _

theorem samePosition (k : ∀ n, matchOn L s j (U n) (B n)) (h : Chain U)
    (v : ∀ n i, i < lo (U n) → r i = look (U n) i) (i : N M) (e : L ≤ i) :
    r i = lens s j (lim B i) := by
  have a := tll (next i) (h.size (S i))
  have b := (k (S i)).2 i e (tll a (k _).1)
  rw [ite_eq_left a] at b
  exact (v _ i a).trans b

def Reach (first : Prop) (f : Fn M) (v : M.obj) :=
  ∃ p q : Fn M, Inside p ∧ Inside q ∧ Follows first f p q ∧ result p q = v

theorem sync (first : Prop) (a : Inside f) (b : Inside g) (c : Inside h) :
    ∃ v, M.mem v (Q M) ∧ Reach first f v ∧ Reach first g v ∧ Reach first h v := by
  let s := other M first
  let L := S (plus (lo (firstWord first f)) (plus (lo (firstWord first g)) (lo (firstWord first h))))
  obtain ⟨B,x,y,z,d,d₀,u,v,w,k⟩ := schedule first a b c L
  have y₁ := inShift 0 d u.1
  have z₁ := inShift 1 y₁ v.1
  obtain ⟨p,q,i,j,r,U,a',ea,l,ll'⟩ :=
    replay u.1 (inActions s 0 d) u.2.1 u.2.2
  obtain ⟨p',q',i',j',r',V,b',eb,m,mm'⟩ :=
    replay v.1 (inActions s 1 y₁) v.2.1 v.2.2
  obtain ⟨p'',q'',i'',j'',r'',W,c',ec,o,oo'⟩ :=
    replay w.1 (inActions s (two M) z₁) w.2.1 w.2.2
  have a₀ : lo (U 0) < L := by rw [ea]; exact ltS.mpr (leP _ _)
  have b₀ : lo (V 0) < L := by rw [eb]; exact ltS.mpr (ll (leP _ _) (leQ _ _))
  have c₀ : lo (W 0) < L := by rw [ec]; exact ltS.mpr (ll (leQ _ _) (leQ _ _))
  have e := runs_match (s:=s) d a'.internal b'.internal c'.internal a₀ b₀ c₀ d₀ k l m o
  have A := samePosition (fun n => (e n).1) a' ll'
  have C := samePosition (fun n => (e n).2.2.1) b' mm'
  have D := samePosition (fun n => (e n).2.2.2) c' oo'
  have E (n : N M) (l : L ≤ n) :
      edges (path p q) n = edges (path p' q') n ∧
      edges (path p q) n = edges (path p'' q'') n := by
    have t := le_of_lt (llt l (next n))
    unfold edges
    rw [A n l,A _ t,C n l,C _ t,D n l,D _ t]
    exact equalEdges _ _ _
  have fl := (cEdges (Computes.self (pathIn i j))).1
  have gl := (cEdges (Computes.self (pathIn i' j'))).1
  have hl := (cEdges (Computes.self (pathIn i'' j''))).1
  refine ⟨result p q,(q_spec _).mpr ⟨_,rfl⟩,⟨p,q,i,j,r,rfl⟩,⟨p',q',i',j',r',?_⟩,
    p'',q'',i'',j'',r'',?_⟩
  · exact ((cls_eq _ _).mpr (code_tail (n:=L) fl gl (fun n a => (E n a).1))).symm
  · exact ((cls_eq _ _).mpr (code_tail (n:=L) fl hl (fun n a => (E n a).2))).symm
end IU882.Ray
