import IU8101NamedGraphs

/-! Finite products with the sup metric neighbourhoods, including the
nullary product. A word of centre indices codes a basic open box. -/
open IU16410 IU823FO IU8111
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400

def product (M : Model.{u}) (X Dm I : M.obj) : Chart M where
  X := Pt M (Part M X I)
  addr := Subtype.val
  box := Part M X I
  bound := Subtype.property
  near := fun x y n => ∀ i : N M, M.mem i.v I →
    Close M (read M Dm i.v) n (read M x.val i.v) (read M y.val i.v)

def BallBox (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :=
  ∀ i : N M, M.mem i.v I → Close M (read M Dm i.v) (lo k)
    (read M x i.v) (read M (read M C i.v) (look (hi k) i).v)

def Contained (M : Model.{u}) (X Dm C I U : M.obj) (k : N M) :=
  ∀ x, M.mem x (Part M X I) → BallBox M Dm C I x k → M.mem x U

def BoxBits (M : Model.{u}) (I r : M.obj) (k : N M) :=
  ∀ i : N M, M.mem i.v I → M.mem (cp i (cp (lo k) (look (hi k) i))).v r

theorem box_d (I : M.obj) {r : Γ → M.obj} {k : Γ → N M} (v : V A r) (n : Num A k) :
    D A (fun a => BoxBits M I (r a) (k a)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.v.mem (V.const I)).imp ((i.cp (n.up.lo.cp (n.up.hi.look i))).v.mem v.up)

theorem contained_d (X Dm C I U : M.obj) {k : Γ → N M} (n : Num A k) :
    D A (fun a => Contained M X Dm C I U (k a)) := by
  unfold Contained BallBox Close Sets.atPair
  repeat' first | with_reducible apply Num.look | fo2

theorem box_test {B : Chart M} {f : M.obj → M.obj} (s : Stream B f) (I : M.obj) (k : N M) :
    Test B (fun z => BoxBits M I (f z) k) := by
  unfold BoxBits
  apply test_all
  · exact fun n v => (n.v.mem (V.const I)).imp ((n.cp ((Num.const (lo k)).cp
      ((Num.const (hi k)).look n))).v.mem (s.defn v))
  exact fun _ => (test_const _ _).imp (s.bits _)

theorem box_packed (M : Model.{u}) (Dm C I x : M.obj) (k : N M) :
    BoxBits M I (pack M Dm C I x) k ↔ BallBox M Dm C I x k := by
  apply forall_congr'
  intro i
  constructor <;> intro h u <;> specialize h u
  · rwa [← slice_bit,slice_pack _ _ _ _ _ u,code_bit] at h
  · rwa [← slice_bit,slice_pack _ _ _ _ _ u,code_bit]

variable {X Dm C R I U x : M.obj} {n : N M}

theorem box_neighborhood (p : Codes M X Dm C R) (a : M.sub I (initial M n.v))
    (o : (product M X Dm I).IsOpen ((product M X Dm I).test U))
    (hx : M.mem x (Part M X I)) :
    M.mem x U ↔ ∃ k : N M, Contained M X Dm C I U k ∧ BoxBits M I (pack M Dm C I x) k := by
  constructor
  · intro b
    obtain ⟨m,l⟩ := o ⟨x,hx⟩ b
    let F := fun i : N M => index M (code M (read M Dm i.v)
      (read M C i.v) (read M x i.v)) (S m)
    have t : Inside F := by
      apply graph_exists
      let i := (Num.norm (V.root M)).v
      exact indexN (codeV ((V.const _).rd i) ((V.const _).rd i) ((V.const _).rd i)) (Num.const _)
    let k := cp (S m) (IU823FO.tab n F)
    have e : lo k = S m := lo_cp _ _
    have c : BallBox M Dm C I x k := by
      intro i hi
      have b' := ((mem_part _ _ _ _).mp hx).2 _ hi
      have hit := hit_code (p.atCoord i) b'
      unfold k
      rw [hi_cp,lo_cp,look_tab t ((lt_prefix n i).mp (a _ hi))]
      exact (code_bit _ _ _ _ _ _).mp (chosen_at hit (S m)).1
    refine ⟨k,?_,(box_packed _ _ _ _ _ _).mpr c⟩
    intro y hy r
    apply l ⟨y,hy⟩
    intro i hi
    have t₁ := c i hi
    have t₂ := r i hi
    rw [e] at t₁ t₂
    exact (p.atCoord i).dense.2.2.2.2 m _ _ _
      (((mem_part _ _ _ _).mp hx).2 _ hi) (((mem_part _ _ _ _).mp hy).2 _ hi)
      ((p.atCoord i).dense.2.1 _) t₁ t₂
  · rintro ⟨k,c,h⟩
    exact c x hx ((box_packed _ _ _ _ _ _).mp h)

theorem inverse_product {B : Chart M} {f : M.obj → M.obj} (s : Stream B f)
    (p : Codes M X Dm C R) (a : M.sub I (initial M n.v))
    (b : (product M X Dm I).Borel ((product M X Dm I).test U)) :
    Test B (fun z => ArrayTest M Dm C R I (f z) ∧ M.mem (unpack M X Dm C I (f z)) U) := by
  have u : M.sub I M.omega := fun i t => prefix_sub n i (a i t)
  have v : DefMap M (fun z => unpack M X Dm C I (f z)) :=
    fun k => unpackV _ _ _ _ (s.defn k)
  have j := array_test s Dm C R I
  apply pull j v _ _ U b
  · intro x h
    exact ⟨⟨_,(array_spec p u (s.sub x) h).1⟩,rfl⟩
  intro E _ o
  have r : Test B (fun z => ∃ k : N M, Contained M X Dm C I E k ∧ BoxBits M I (f z) k) :=
    test_ex (fun i t => (contained_d X Dm C I E i).and (box_d I (s.defn t) i))
      (fun k => (test_const _ _).and (box_test s I k))
  apply (j.and r).on_chart (j.1.and ((v (V.root M)).mem (V.const _)))
  intro x
  apply and_congr_right
  intro h
  obtain ⟨hx,e⟩ := array_spec p u (s.sub x) h
  have w := box_neighborhood p a o hx
  rw [e] at w
  exact w.symm

end IU8101.FO
