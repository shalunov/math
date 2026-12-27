import F223Cartesian
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def terms (Y : N M → Prop) (A : N M → N M → Prop) (t : Prop) (i : N M) := side Y (A i) t
def reverse (A : N M → N M → Prop) (j i : N M) := A i j

theorem terms_card (x : finite X) (y : finite Y') (d : SeqDef M A₁) (t : Prop) :
    IU821FO.Card (blocks X (terms Y' A₁ t)) (count (blocks X (terms Y' A₁ t))) := by
  obtain ⟨b,e⟩ := (grid_fin x y).2
  exact counted (fun i => (x.1 i.lo).and (side_seq y.1 d t i.lo i.hi))
    ⟨b,fun i u => e i ⟨u.1,u.2.1⟩⟩

theorem flip_terms (h : IU821FO.Card (blocks X (terms Y' A₁ True)) m) :
    IU821FO.Card (blocks Y' (terms X (reverse A₁) True)) m :=
  flip_pair h (fun _ _ => ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩⟩)

theorem flip_negative (h : IU821FO.Card (blocks X (terms Y' A₁ False)) m) :
    IU821FO.Card (blocks Y' (terms X (reverse A₁) False)) m :=
  flip_pair h (fun _ _ => ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩⟩)

theorem exchange (ad : AD M) (x : finite X) (y : finite Y') (d : SeqDef M A₁)
    (b : SeqDef M B₁) (c : SeqDef M C₁)
    (p : IU821FO.Card (blocks X B₁) m) (q : IU821FO.Card (blocks Y' C₁) n)
    (left : ∀ i, X i → ∃ l, IU821FO.Card (B₁ i) l ∧
      plus (marked Y' (A₁ i) False) l ≤ marked Y' (A₁ i) True)
    (right : ∀ j, Y' j → ∃ l, IU821FO.Card (C₁ j) l ∧
      marked X (reverse A₁ j) True ≤ plus (marked X (reverse A₁ j) False) l) : m ≤ n := by
  have a := terms_card x y d True
  have z := terms_card x y d False
  have r : SeqDef M (reverse A₁) := fun i j => d j i
  apply drop_add (a:=count (blocks X (terms Y' A₁ False)))
  apply ll (blocks_le ad x.1 (mergeD (side_seq y.1 d False) b)
    (side_seq y.1 d True) (blocks_add z p) a _)
    (blocks_le ad y.1 (side_seq x.1 r True) (mergeD (side_seq x.1 r False) c)
      (flip_terms a) (blocks_add (flip_negative z) q) _)
  · intro i h
    obtain ⟨l,e,g⟩ := left i h
    have v := fun t => side_card y.1 y.2 (SeqDef.row d i) t
    exact (embeds_iff (points_card (v False) e) (v True)).mpr g
  intro i h
  obtain ⟨l,e,g⟩ := right i h
  have v := fun t => side_card x.1 x.2 (SeqDef.row r i) t
  exact (embeds_iff (v True) (points_card (v False) e)).mpr g

def box (f g : Fn M) (i : N M) := grid (below (f i)) (below (g i))
theorem boxD (v : Inside f) (w : Inside g) : SeqDef M (box f g) :=
  fun i j => (j.lo.lt ((FnV.fixed v).call i)).and (j.hi.lt ((FnV.fixed w).call i))

def markedLevel (n : N M) (B : N M → Prop) (i j : N M) := B i ∧ Level n j

theorem markedLevel_card {C : N M → Prop} (n i : N M) :
    IU821FO.Card (markedLevel n C i) (if C i then pow n else 0) := by
  by_cases h : C i
  · have z : markedLevel n C i = Level n := by funext j; simp [markedLevel,h]
    rw [ite_eq_left h,z]
    exact level_count _
  rw [ite_eq_right h]
  exact IU821FO.Card.zero (fun _ t => h t.1)

theorem marked_blocks {C : N M → Prop} (p : LocalPred M C) (n : N M)
    (h : IU821FO.Card (fun i => X i ∧ C i) m) (d : LocalPred M X) :
    IU821FO.Card (blocks X (markedLevel n C)) (stretch m n) := by
  have z : blocks X (markedLevel n C) = Copies (fun i => X i ∧ C i) n := by
    funext i
    exact propext ⟨fun u => ⟨_,_,(unpair _).symm,⟨u.1,u.2.1⟩,u.2.2⟩,
      fun u => let v := (unpack u).2; ⟨v.1.1,v.1.2,v.2⟩⟩
  rw [z]
  exact copy_count (fun i => (d i).and (p i)) h n

end IU223FO.Fixed
