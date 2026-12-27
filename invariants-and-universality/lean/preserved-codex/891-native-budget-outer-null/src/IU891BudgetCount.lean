import IU891BudgetCell

/-! An internal counter advances once per fresh accepted word. Its
    graph injects into the current family, without any enumeration
    of an internal finite ordinal outside the model. -/
open IU823FO IU881 Classical
open IU881.Freeze IU881.Shift
open IU862.Native.Bridge (bits bits_spec encode encode_binary encode_decode
  decode decode_encode binary_iff vDecode)
open IU.SmallTests (MapTo Get Sub BorelSet Borels Probability PositiveAt OuterNull
  Cylinder DisjointIn JoinSet)
open IU821FO (pow pow_pos stretch)
noncomputable section
namespace IU891.Timed.Budget
universe u
attribute [local instance] IU891.Timed.structureOf
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {M : Model.{u}} {X Y O a b c d f g s t r w x y μ : M.obj}
variable {n i j k l m : N M} {z : Real M}
variable {Γ : Type u} {A : Ctx M Γ} {L Q : Γ → M.obj} {p q : Γ → N M}


theorem grow (h : inj M n.v X f) (out : ¬ M.mem w X) :
    ∃ g, inj M (S n).v (tag M X w) g := by
  obtain ⟨g,now,old⟩ := extend_graph M n.v n.v f w
  have read_old (x : M.obj) (hx : M.mem x n.v) : read M g x = read M f x :=
    old _ hx (by rintro rfl; exact ir n hx)
  have split (x : M.obj) : M.mem x (S n).v ↔ M.mem x n.v ∨ x = n.v := tag_mem
  refine ⟨g,fun x hx => tag_mem.mpr ?_,fun x y hx hy e => ?_⟩
  · rcases (split x).mp hx with l|rfl
    · rw [read_old x l]
      exact .inl (h.1 _ l)
    · exact .inr now
  · rcases (split x).mp hx with l|rfl <;> rcases (split y).mp hy with t|rfl
    · rw [read_old x l,read_old y t] at e
      exact h.2 _ _ l t e
    · rw [read_old x l,now] at e
      exact (out (e ▸ h.1 _ l)).elim
    · rw [now,read_old y t] at e
      exact (out (e.symm ▸ h.1 _ t)).elim
    · rfl

theorem index_bound (h : inj M j.v (level O (plus k m)) g) (e : budget M O k) :
    j ≤ pow m := by
  obtain ⟨f,v,u⟩ := e m
  let t : Fn M := fun i => word m (read M f (read M g i.v))
  have d : Inside t := graph_exists
    (wordN (Num.const m) ((V.const f).rd ((V.const g).rd (Num.norm (V.root M)).v)))
  have card : IU821FO.Card (fun i => i < j) j :=
    IU821FO.Lists.card (f:=id) ⟨fun _ _ _ _ a => a,fun x =>
      ⟨fun a => ⟨x,a,rfl⟩,by rintro ⟨i,l,rfl⟩; exact l⟩⟩
      (graph_exists (Num.norm (V.root M)))
  apply card.le (IU821FO.level_count m) d
  · exact fun i _ => ⟨view M (read M f (read M g i.v)),rfl⟩
  · intro i l a b ht
    have sa := (level_mem _ _ _).mp (h.1 i.v a)
    have sb := (level_mem _ _ _).mp (h.1 l.v b)
    exact N.ext (h.2 _ _ a b (u _ _ sa sb (word_unique (v _ sa) (v _ sb) ht).2))

end IU891.Timed.Budget
