import O8111History

/-! The internal arena includes all numerical moves at each realized position. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {a b c : Γ → M.obj}
variable {O U G X α β : M.obj} {x y n d : N M} {p q : Plays M}

namespace Reach

def Hit (O : M.obj) (x : N M) :=
  ∃ (p : Plays M) (n : N M), x = left p n ∧ M.mem (front p n).v O

theorem hitD (O : M.obj) (m : Num A i) : D A (fun t => Hit O (i t)) := by
  let R := fun x : N M => ∃ z n, x = left (playAt M z) n ∧ M.mem (cellFront M z n).v O
  have d : D A (fun t => R (i t)) := by
    apply D.ex; apply D.exN
    let n := Num.norm (V.last A.up)
    let z := (V.last A).up
    exact (m.up.up.eq (leftD z n)).and
      (((playBasis M).frontD ((playBasis M).normD z) n).v.mem (V.const O))
  apply d.congr
  intro t
  constructor
  · exact fun ⟨z,n,h⟩ => ⟨playAt M z,n,h⟩
  rintro ⟨p,n,h,l⟩
  exact ⟨(plays M).addr p,n,by rw [play_fix,cellFront,(playBasis M).fix p]; exact ⟨h,l⟩⟩

theorem hit_left (O : M.obj) (p : Plays M) (n : N M) :
    Hit O (left p n) ↔ M.mem (front p n).v O := by
  constructor
  · rintro ⟨q,m,h,t⟩
    obtain ⟨rfl,e⟩ := (left_iff _ _ _ _).mp h
    have f : front p n = front q n := ((playBasis M).near p q n).mp e
    rwa [f]
  exact fun h => ⟨p,n,rfl,h⟩

theorem no_right (O : M.obj) (p : Plays M) (n : N M) : ¬Hit O (right p n) :=
  fun ⟨q,m,e,_⟩ => distinct q p m n e.symm

theorem hit_valid (h : Hit O x) : Valid x := by
  obtain ⟨p,n,rfl,_⟩ := h
  exact ⟨p,n,.inl rfl⟩

theorem positions (O : M.obj) :
    ∃ X Y T : M.obj, M.sub X M.omega ∧ M.sub Y X ∧ M.sub T M.omega ∧
      (∀ x : N M, M.mem x.v X ↔ Valid x) ∧
      (∀ x : N M, M.mem x.v Y ↔ Hit O x) ∧
      (∀ x d y : N M, M.mem (cp (cp x d) y).v T ↔ Valid x ∧ advance x d = y) ∧
      ∀ x d : N M, M.mem x.v X → M.mem (advance x d).v X := by
  let z := Num.norm (V.root M)
  obtain ⟨X,a⟩ := sep M.omega (validD z)
  obtain ⟨Y,b⟩ := sep M.omega (hitD O z)
  obtain ⟨T,c⟩ := sep M.omega ((validD z.lo.lo).and ((advanceD z.lo.lo z.lo.hi).eq z.hi))
  have v (x : N M) : M.mem x.v X ↔ Valid x := by rw [a,asN_v,and_iff_right x.ok]
  refine ⟨X,Y,T,fun _ h => ((a _).mp h).1,?_,fun _ h => ((c _).mp h).1,v,?_,?_,
    fun x d h => (v _).mpr (all_moves ((v _).mp h) d)⟩
  · intro t h
    obtain ⟨e,f⟩ := (b t).mp h
    exact (a t).mpr ⟨e,hit_valid f⟩
  · intro x
    rw [b,asN_v,and_iff_right x.ok]
  intro x d y
  rw [c,asN_v,and_iff_right (cp (cp x d) y).ok,lo_cp,hi_cp,lo_cp,hi_cp]

/-- First turns require one child, second turns require all children. -/
def Force (P : N M → Prop) (x : N M) :=
  (lo x = 0 ∧ ∃ d, P (advance x d)) ∨ (lo x ≠ 0 ∧ ∀ d, P (advance x d))

theorem force_mono {P Q : N M → Prop} (f : ∀ y, P y → Q y) :
    Force P x → Force Q x := by
  rintro (⟨e,d,h⟩|⟨e,h⟩)
  · exact .inl ⟨e,d,f _ h⟩
  exact .inr ⟨e,fun d => f _ (h d)⟩

end Reach

end IU8111DC
