import MartinLR.Wang.Reindex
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

variable {r₀ K₀ : Real M}

theorem invert (d : Computes (bit x) p) (sur : ∀ i, ∃ j, p j = i)
    (inj : ∀ i j, p i = p j → i = j) :
    ∃ q, Computes (bit x) q ∧ (∀ i, q (p i) = i) ∧ (∀ i, p (q i) = i) := by
  let q := fun i => (sur i).choose
  have e (i) : p (q i) = i := (sur i).choose_spec
  refine ⟨q,?_,fun i => inj _ _ (e (p i)),e⟩
  apply search_graph (Q:=fun i j _ => p j = i)
  · exact Check.eq (d.ap ident.right.left) ident.left
  exact fun j k => ⟨fun b => ⟨0,by rw [← b,e]⟩,fun ⟨_,h⟩ => inj _ _ ((e _).trans h.symm)⟩

theorem image_cancel (d : Inside p) (f : Inside q) (e : ∀ i, p (q i) = i) (a : Real M) :
    image q (image p a) = a := by
  apply Real.by_bit
  intro i
  rw [image_bit f,image_bit d,e]

theorem image_degree (d : Computes (bit x) p) (f : Computes (bit x) q)
    (r : ∀ i, p (q i) = i) (a : Real M) :
    degree (join x (image p a)) = degree (join x a) := by
  apply (degree_eq _ _).mpr
  refine ⟨join_le (join_l _ _) (imagePC (Computes.trans (join_l _ _) d) (join_r _ _)),
    join_le (join_l _ _) ?_⟩
  have v := imagePC (Computes.trans (join_l x (image p a)) f) (join_r _ _)
  rwa [image_cancel d.1 f.1 r] at v

theorem reindex (h : Full o) (d : Computes (bit x) p) (sur : ∀ i, ∃ j, p j = i)
    (cmp : ∀ i j, Lt r₀ (p i) (p j) ↔ Lt o i j) (u : Marks.RandomMark x r₀ a) :
    Marks.RandomMark x o (image p a) ∧ degree (join x (image p a)) = degree (join x a) := by
  have inj : ∀ i j, p i = p j → i = j := by
    intro i j b
    apply Classical.byContradiction
    intro e
    have no (i j) (t : p i = p j) (v : Lt o i j) : False := by
      have l := (cmp i j).mpr v
      rw [t] at l
      exact h.1.1.2.1 j ((cmp j j).mp l)
    exact (h.1.1.2.2.2 i j (h.2.1 _) (h.2.1 _) e).elim (no i j b) (no j i b.symm)
  obtain ⟨q,f,l,r⟩ := invert d sur inj
  obtain ⟨m,P,g,w⟩ := u
  refine ⟨⟨image_random d f.1 l r m,_,effective_pull f g,?_,?_⟩,
    image_degree d f r _⟩
  · change P (image q (image p a))
    rw [image_cancel d.1 f.1 r];exact w.1
  intro i y t v e
  rw [image_bit d.1] at e
  have b : ∀ j, Lt r₀ j (p i) → bit a j = bit (image q y) j := by
    intro j b
    rw [image_bit f.1]
    have g := v (q j) ((cmp _ _).mp (by rw [r];exact b))
    rwa [image_bit d.1,r] at g
  have c := w.2 (p i) _ t b e
  rwa [image_bit f.1,l] at c

theorem present (h : Full o) (v : TLe o x)
    (d : Computes (bit x) p) (sur : ∀ i, ∃ j, p j = i)
    (cmp : ∀ i j, Lt r₀ (p i) (p j) ↔ Lt (bits o) i j)
    (m : Marks.RandomMark x r₀ a) :
    Marks.RandomMark x (bits o) (image p a) ∧
      degree (join x a) = degree (hierarchy o x) ∧
      ∀ k, degree (join x (lower o (image p a) k)) =
        degree (join x (lower o (columns o x) k)) := by
  obtain ⟨u,g⟩ := reindex (bits_full h) d sur cmp m
  obtain ⟨e,t⟩ := mark_hierarchy h v u
  exact ⟨u,g.symm.trans e,t⟩

def combined (j : N M) := Hyp.package (lo j) (hi j)
def initial (j : N M) := firstAddress (lo j) (hi j)

theorem sum_read (h : Full o) (g : Full K₀) (u : TLe o x) (w : TLe K₀ x)
    (m : Marks.RandomMark x (sumOrd (bits o) (bits K₀)) a) :
    Marks.RandomMark x (bits (sumOrd o K₀)) (image combined a) ∧
      degree (join x a) = degree (hierarchy (sumOrd o K₀) x) ∧
      ∀ k, degree (join x (lower (sumOrd o K₀) (image combined a) k)) =
        degree (join x (lower (sumOrd o K₀) (columns (sumOrd o K₀) x) k)) := by
  apply present (p:=combined) (sum_full h g) (sum_le u w) (packagePC _) _ _ m
  · intro i
    obtain ⟨j,n,e⟩ := package_onto i
    exact ⟨cp j n,by rw [combined,lo_cp,hi_cp];exact e⟩
  intro i j
  rw [bit_order];exact package_order _ _ _ _ _ _

theorem first_read (h : Full o) (u : TLe o x)
    (m : Marks.RandomMark x (sumOrd (natural M) (bits o)) a) :
    Marks.RandomMark x (bits (onePlus o)) (image initial a) ∧
      degree (join x a) = degree (hierarchy (onePlus o) x) ∧
      ∀ k, degree (join x (lower (onePlus o) (image initial a) k)) =
        degree (join x (lower (onePlus o) (columns (onePlus o) x) k)) := by
  apply present (p:=initial) (first_full h) (onePlus_le u) (first_addressPC _) _ _ m
  · intro i
    obtain ⟨j,n,e⟩ := first_address_onto i
    exact ⟨cp j n,by rw [initial,lo_cp,hi_cp];exact e⟩
  intro i j
  rw [bit_order];exact first_address_order h _ _ _ _

end MartinLR.Wang
