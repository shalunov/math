import MartinLR.Wang.Cuts
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Wang
open MartinLR.Hyp RR.Internal
open IU8114.Finite
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {o a z : Real M} {p q c d l h : Fn M} {u₁ u₂ : N M}
variable {B C L : Γ → N M} {Z : Γ → Real M}
open Computes

variable {K₀ : Real M}

/-- Append an entire countable tail to arbitrary old rows. The output
is in the join coding, with a checked canonical reindexing. -/
theorem append_ordered (k : Full K₀) (v : Upper K₀ x b)
    (h : Full o) (u : TLe o x) (r : Marks.RandomMark x (bits o) a) :
    Full (sumOrd o K₀) ∧ Upper (sumOrd o K₀) x b ∧
    ∃ y, Marks.RandomMark x (sumOrd (bits o) (bits K₀)) (join a y) ∧
      Marks.RandomMark x (bits (sumOrd o K₀)) (image combined (join a y)) ∧
      (∀ i n, bit (image combined (join a y)) (cp (ev i) n) = bit a (cp i n)) ∧
      degree (join x (join a y)) = degree (hierarchy (sumOrd o K₀) x) ∧
      TLe b (join x (join a y)) ∧ TLe (jump (jump b)) (join x (join a y)) := by
  obtain ⟨g,l,y,t,e⟩ := extend_order k v h u r
  obtain ⟨q,d,_⟩ := sum_read h k u v.1 t
  refine ⟨g,l,y,t,q,?_,d,bound_read l d⟩
  intro i n
  rw [image_bit (show Inside combined from (packagePC (bit x)).1),combined,lo_cp,hi_cp,pack_even]
  exact e _

theorem append_first (k : Full K₀) (v : Upper K₀ x b)
    (r : Marks.RandomMark x (natural M) a) :
    Full (onePlus K₀) ∧ Upper (onePlus K₀) x b ∧
      ∃ y, Marks.RandomMark x (sumOrd (natural M) (bits K₀)) (join a y) ∧
        Marks.RandomMark x (bits (onePlus K₀)) (image initial (join a y)) ∧
        (∀ n, bit (image initial (join a y)) (cp 0 n) = bit a n) ∧
        degree (join x (join a y)) = degree (hierarchy (onePlus K₀) x) ∧
        TLe b (join x (join a y)) ∧ TLe (jump (jump b)) (join x (join a y)) := by
  obtain ⟨y,t⟩ := Marks.append_mark k r
  obtain ⟨q,d,_⟩ := first_read k v.1 t
  refine ⟨first_full k,v.prepend k,y,t,q,?_,d,bound_read (v.prepend k) d⟩
  intro n
  rw [image_bit (show Inside initial from (first_addressPC (bit x)).1),
    initial,lo_cp,hi_cp,firstAddress,ite_eq_left rfl]
  exact (join_spec _ _ n).1

theorem all_first (k : Full K₀) (v : Upper K₀ x b)
    (m : Marks.RandomMark x (sumOrd (natural M) (bits K₀)) a) :
    TLe b (join x a) ∧ TLe (jump (jump b)) (join x a) :=
  bound_read (v.prepend k) (first_read k v.1 m).2.1

theorem all_appended (k : Full K₀) (v : Upper K₀ x b)
    (h : Full o) (u : TLe o x)
    (m : Marks.RandomMark x (sumOrd (bits o) (bits K₀)) a) :
    TLe b (join x a) ∧ TLe (jump (jump b)) (join x a) :=
  bound_read (v.append k h u) (sum_read h k u v.1 m).2.1

/-- In the lead's LR setting one fixed K works on a cone. Every mark
in the appended order reads the same upper witness and its double jump.
Every given one-row mark actually occurs as the old row in such a mark. -/
theorem lr_marks (ad : AD M) {F : Real M → M.obj} (f : DegreeMap F)
    (c : Cof (fun x => ∃ A B, F x = degree A ∧ HYP x B ∧
      ∀ z, MartinLof B z → MartinLof A z)) :
    ∃ K : Real M, Full K ∧ Full (onePlus K) ∧ OnCone (fun x =>
      ∃ A B, F x = degree A ∧ Upper K x B ∧
        (∀ z, MartinLof B z → MartinLof A z) ∧
        (∀ a, Marks.RandomMark x (natural M) a →
          ∃ y, Marks.RandomMark x (sumOrd (natural M) (bits K)) (join a y)) ∧
        ∀ m, Marks.RandomMark x (sumOrd (natural M) (bits K)) m →
          TLe B (join x m) ∧ TLe (jump (jump B)) (join x m)) := by
  obtain ⟨K,h,v,t⟩ := fixed_lr ad f c
  refine ⟨K,h,first_full h,v,fun x l => ?_⟩
  obtain ⟨A,B,e,p,w⟩ := t x l
  exact ⟨A,B,e,p,w,fun _ r => Marks.append_mark h r,fun _ m => all_first h p m⟩

end MartinLR.Wang
