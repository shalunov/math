import BallotCount

/-! Numeric strict majority and the failure of the half-price injection
are equivalent on every internally listed bank. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section
local infixl:65 " ⊞ " => h.stakeAdd
local infix:50 " ≼ " => stakeLe
local infix:50 " ≺ " => stakeLt
local notation "Z" => h.bz
local notation "S" => h.bs
variable {a b c d i j k : BN M}
local notation "D₂" => h.stDouble
local notation "D₄" => h.stFour

variable {o X Y H B f g : V}
include h

theorem ballot_flip (X Y : V) : Room M (h.prod X Y) (h.prod Y X) := by
  apply h.room_rel (fun x y => ∃ a b, x = M.op a b ∧ y = M.op b a) (by zf_form)
  · intro x hx
    obtain ⟨a,b,ha,hb,rfl⟩ := h.prod_iff.mp hx
    refine ⟨_,h.op_mem.mpr ⟨hb,ha⟩,⟨_,_,rfl,rfl⟩,?_⟩
    rintro _ _ ⟨_,_,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    rfl
  · rintro _ _ _ _ _ ⟨_,_,rfl,rfl⟩ ⟨_,_,rfl,e⟩
    obtain ⟨rfl,rfl⟩ := h.op_inj.mp e
    rfl

theorem ballot_le : Room M a.val b.val ↔ a ≼ b := by
  refine ⟨?_,h.room_sub⟩
  rintro ⟨f,t⟩
  apply (h.st_lt_or b a).resolve_left
  intro lt
  let P := fun x y : V => y = x
  obtain ⟨r,fr,er⟩ := h.function b.val a.val P (by unfold P; zf_form)
    (fun x hx => ⟨x,h.st_le lt x hx,rfl,fun _ _ e => e⟩)
  have inj : M.Injects r b.val a.val := ⟨fr,fun _ _ _ m n =>
    ((er _ _).mp m).2.2.symm.trans ((er _ _).mp n).2.2⟩
  obtain ⟨x,e⟩ := h.coin_onto (h.df_nat b.property) inj t _ lt
  obtain ⟨hx,_,eq⟩ := (er _ _).mp e
  exact h.nonmem_self (eq.symm ▸ hx)

theorem ballot_half (fe : Lists M f a.val B) (ge : Lists M g b.val H) :
    M.DPrice (M.succ M.zero) B H ↔ D₂ a ≼ b := by
  have inv := h.coin_inverse fe.1 fe.2
  constructor
  · intro small
    apply h.ballot_le.mp
    exact h.room_join (h.st_tag_eq a).2 (h.room_join (h.room_tag ⟨f,fe.1⟩)
      (h.room_join (h.ballot_flip B M.two)
        (h.room_join (h.coin_bit_price small) (h.coin_inverse ge.1 ge.2))))
  · intro le
    have bit : Room M (h.space (M.succ M.zero) M.two) M.two := by
      apply h.room_rel (fun x y => M.App x M.zero y) (by zf_form)
      · intro x hx
        obtain ⟨y,hy,e,un⟩ := (h.space_iff.mp hx).2 _ h.ord_next
        exact ⟨y,hy,e,fun _ _ => un _⟩
      · intro x y t hx hy xt yt
        have fx := h.space_iff.mp hx
        apply h.fun_ext fx (h.space_iff.mp hy)
        intro i hi v xv
        obtain rfl := (h.succ.mp hi).resolve_left h.empty
        exact h.app_unique fx xt xv ▸ yt
    apply h.dprice_iff.mpr
    exact h.room_join (h.room_prod bit inv) (h.room_join (h.ballot_flip M.two a.val)
      (h.room_join (h.st_tag_eq a).1 (h.room_join (h.room_sub le) ⟨g,ge.1⟩)))

theorem tally_exact (r : h.BR o) (x n : BN M)
    (glist : Lists M g n.val H) (sub : M.Sub B H)
    (test : ∀ j : BN M, ∀ y, M.App g j.val y → (M.E y B ↔ r (h.bp x j) ≠ Z)) :
    ¬ M.DPrice (M.succ M.zero) B H ↔ n ≺ D₂ (r.tally (h.bp x n)) := by
  obtain ⟨A,ea⟩ := h.sep M.N
    (fun j => ∃ k, M.Enc h.pairTable x.val j k ∧ ¬ M.App r.g k M.zero)
    (by unfold Enc; zf_form)
  have iff' (j : BN M) : M.E j.val A ↔ r (h.bp x j) ≠ Z := by
    rw [ea]
    constructor
    · rintro ⟨_,k,e,miss⟩ t
      obtain rfl := h.enc_val e (h.benc x j)
      have u := r.app (h.bp x j)
      rw [t] at u
      exact miss u
    · exact fun e => ⟨j.property,_,h.benc x j,fun a => e (r.eq _ _ a)⟩
  obtain ⟨C,f,ec,lis⟩ := h.tally_indices r x n A iff'
  let c := r.tally (h.bp x n)
  let Q := fun i y => ∃ j, M.App f i j ∧ M.App g j y
  have tot (i) (hi : M.E i c.val) : ∃ y, M.E y B ∧ Q i y ∧ ∀ w, M.E w B → Q i w → w = y := by
    obtain ⟨j,hj,ij,un⟩ := lis.1.1.2 _ hi
    obtain ⟨jn,ja⟩ := (ec _).mp hj
    obtain ⟨y,_,jy,un'⟩ := glist.1.1.2 _ jn
    let u : BN M := ⟨j,(h.nat_props n.property).1 _ jn⟩
    refine ⟨_,(test u y jy).mpr ((iff' u).mp ja),⟨j,ij,jy⟩,?_⟩
    rintro w _ ⟨k,ik,kw⟩
    exact un' _ (un _ ik ▸ kw)
  obtain ⟨F,fF,eF⟩ := h.function _ _ Q (by unfold Q; zf_form) tot
  have good : Lists M F c.val B := by
    refine ⟨⟨fF,?_⟩,?_⟩
    · intro i j y a b
      obtain ⟨k,ik,ky⟩ := ((eF _ _).mp a).2.2
      obtain ⟨l,jl,ly⟩ := ((eF _ _).mp b).2.2
      obtain rfl := glist.1.2 _ _ _ ky ly
      exact lis.1.2 _ _ _ ik jl
    · intro y hy
      obtain ⟨j,jy⟩ := glist.2 _ (sub _ hy)
      have jn := (h.app_mem glist.1.1 jy).1
      let u : BN M := ⟨j,(h.nat_props n.property).1 _ jn⟩
      have ja := (iff' u).mpr ((test u y jy).mp hy)
      obtain ⟨i,ij⟩ := lis.2 _ ((ec _).mpr ⟨jn,ja⟩)
      exact ⟨_,(eF _ _).mpr ⟨(h.app_mem lis.1.1 ij).1,hy,_,ij,jy⟩⟩
  rw [h.ballot_half good glist]
  exact ⟨fun e => (h.st_lt_or _ _).resolve_right e,fun t => h.st_not t⟩

end
end IU872.ZF.Ops.Model

