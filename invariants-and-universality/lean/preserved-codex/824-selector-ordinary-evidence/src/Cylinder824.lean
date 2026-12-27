import FiniteWord824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
open IU16410
namespace Brief824.Word
open Indexed Syntax UnionCode
universe u
variable {M : Sets.{u}} (h : ZF M)

def test (B : Prop → Prop) (i j : O M) :=
  ∃ n v : O M, i = pair h n v ∧ M.mem j.val n.val ∧ B (marked M v.val j.val)
abbrev positive := @test M h id
abbrev negative := @test M h Not

theorem test_rel {B : Prop → Prop} {R : Wire M} (r : RelIn M R)
    (eq : ∀ v j, R v j ↔ B (marked M v.val j.val)) :
    RelIn M (test h B) := by
  obtain ⟨E,e⟩ := r
  let q := someQ (someQ (both (Syntax.index 5 1 0 3) (both (.mem 2 1) (cell 6 0 2))))
  refine rel_by h _ q (push M.omega fun _ => E) ?_
  intro x y t
  unfold q
  rw [some_ok]
  constructor
  · rintro ⟨n,z⟩
    obtain ⟨v,z⟩ := (some_ok ..).mp z
    rw [both_ok,index_ok h _ _ _ _ _ rfl,both_ok,mem_ok,cell_ok _ h] at z
    let a : O M := ⟨n,z.1.1⟩
    let b : O M := ⟨v,z.1.2.1⟩
    exact ⟨a,b,Subtype.ext (Address.index_unique h z.1 (Indexed.index h a b)),
      z.2.1,(eq b y).mp ((e b y).mp z.2.2)⟩
  · rintro ⟨a,b,rfl,m,t'⟩
    refine ⟨a.val,(some_ok ..).mpr ⟨b.val,?_⟩⟩
    rw [both_ok,index_ok h _ _ _ _ _ rfl,both_ok,mem_ok,cell_ok _ h]
    exact ⟨Indexed.index h a b,m,(e b y).mpr ((eq b y).mpr t')⟩

theorem pos_rel : RelIn M (positive h) := test_rel h (marks_in h) (fun _ _ => Iff.rfl)
theorem neg_rel : RelIn M (negative h) := by
  refine test_rel h (R := fun v j => ¬marked M v.val j.val) ?_ (fun _ _ => Iff.rfl)
  obtain ⟨E,e⟩ := marks_in h
  refine rel_by h _ (neg (cell 3 1 0)) (fun _ => E) ?_
  intro x y t
  rw [neg_ok,cell_ok _ h]
  exact not_congr (e x y)

theorem at_pair (B : Prop → Prop) (n v j : O M) :
    test h B (pair h n v) j ↔ M.mem j.val n.val ∧ B (marked M v.val j.val) := by
  constructor
  · rintro ⟨a,b,z,p⟩
    obtain ⟨rfl,rfl⟩ := (pair_eq h).mp z
    exact p
  · exact fun p => ⟨n,v,rfl,p⟩

def cylinder (x : M.obj) (i : O M) := requiresAt (positive h) (negative h) (onBit M x) i

theorem cylinder_spec (x : M.obj) (n v : O M) :
    cylinder h x (pair h n v) ↔
      ∀ j, M.mem j n.val → (M.app x j = M.one ↔ marked M v.val j) := by
  constructor
  · rintro ⟨p,m⟩ j hj
    let k : O M := ⟨_,h.lt_nat n.property hj⟩
    exact ⟨fun e => Classical.byContradiction fun b => m k ⟨n,v,rfl,hj,b⟩ e,
      fun a => p k ⟨n,v,rfl,hj,a⟩⟩
  · intro f
    constructor
    · intro j u
      obtain ⟨m,a⟩ := (at_pair h id n v j).mp u
      exact (f _ m).mpr a
    · intro j u
      obtain ⟨m,a⟩ := (at_pair h Not n v j).mp u
      exact fun c => a ((f _ m).mp c)

theorem bit_cover {x : M.obj} (rx : real M x) (j : O M) :
    onBit M x j ↔ ∃ i, positive h i j ∧ cylinder h x i := by
  constructor
  · intro a
    let n := next h j
    have jn : M.mem j.val n.val := (h.succ_iff ..).mpr (.inl rfl)
    obtain ⟨v,nv,m⟩ := real_marks h rx n.property
    let b : O M := ⟨v,nv⟩
    exact ⟨pair h n b,⟨n,b,rfl,jn,(m _ jn).mpr a⟩,
      (cylinder_spec h _ n b).mpr fun k hk => (m _ hk).symm⟩
  · exact fun ⟨_,p,c⟩ => c.1 j p
end Brief824.Word
