import RR.ModelReadList
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Reading
variable {a r' : Real M} {U : Real M} {b t d L : N M} {P Q : Real M → Prop}

variable {mode : Bool}

variable {R : Real M} {H : Real M → Real M} {G : Real M → Prop}

def loss (i : N M) := plus (S (S 1)) (S i)
def precision (i : N M) := S (S (loss i))

/-- Two comparisons with internal closed classes. For a marked prefix
the false part of G costs at most 2^(-precision i) conditionally.
For an unmarked prefix the true part has a gap of at least half that.
The comparisons involve no choice of representatives. -/
structure Margins (G : Real M → Prop) (H : Real M → Real M) (R : Real M) : Prop where
  marked : ∀ i a m W, Trigger R i m a →
    (∀ x, ¬OpenAt W 0 x → G x ∧ ¬bit (H x) i = 1) →
    Cut false W (precision i) a m
  unmarked : ∀ i a m W, ¬ Trigger R i m a →
    (∀ x, ¬OpenAt W 0 x → G x ∧ bit (H x) i = 1) →
    Cut true W (S (precision i)) a m

def Extra (G : Real M → Prop) (H : Real M → Real M) (R : Real M) (i : N M) (x : Real M) :=
  G x ∧ Accept R i x ∧ ¬bit (H x) i = 1
def Miss (G : Real M → Prop) (H : Real M → Real M) (R : Real M) (i : N M) (x : Real M) :=
  G x ∧ ¬Accept R i x ∧ bit (H x) i = 1

def MapD (H : Real M → Real M) := ∀ {Γ : Type u} {A : Ctx M Γ}
  {x : Γ → Real M}, RV A x → RV A (fun z => H (x z))

theorem extraD (g : Region M G) (h : MapD H) (R : Real M) :
    ChoiceDef M (Extra G H R) :=
  fun i x => (g x).and ((acceptD R i x).and ((bitD (h x) i).eq (Num.const 1)).neg)
theorem missD (g : Region M G) (h : MapD H) (R : Real M) :
    ChoiceDef M (Miss G H R) :=
  fun i x => (g x).and ((acceptD R i x).neg.and ((bitD (h x) i).eq (Num.const 1)))

theorem extra (ad : AD M) (g : Region M G) (h : MapD H)
    (v : Margins G H R) (i : N M) :
    Thin (Extra G H R i) (S (loss i)) := by
  apply from_closed ad (fun x => extraD g h R (Num.const _) x)
  intro W e
  apply closed_small (F:=Trigger R i) (fun m x => triggerD R (Num.const _) m x)
    (triggerL R i)
  · exact fun m a p => v.marked i a m W p (fun x t => ⟨(e x t).1,(e x t).2.2⟩)
  exact fun x t => (e x t).2.1

theorem miss (ad : AD M) (g : Region M G) (h : MapD H)
    (v : Margins G H R) (i k : N M) : Thin (Miss G H R i) k := by
  apply from_closed ad (fun x => missD g h R (Num.const _) x)
  intro W e
  apply closed_gap (b:=S (precision i))
  intro a m
  by_cases p : Trigger R i m a
  · apply empty_at
    intro x c
    exact not_not.mp fun l => (e x l).2.1 ⟨m,triggerL R i m a x c p⟩
  exact v.unmarked i a m W p (fun x t => ⟨(e x t).1,(e x t).2.2⟩)

theorem reverse (ad : AD M) (g : Region M G) (h : MapD H) (v : Margins G H R) :
    Thin (fun x => G x ∧ Listing.run (decode M) (join R (Listing.graph x)) ≠ H x)
      (S (S 1)) := by
  let P := fun i x => Extra G H R i x ∨ Miss G H R i x
  have p : ChoiceDef M P := fun i x => (extraD g h R i x).or (missD g h R i x)
  have e (i) : Thin (P i) (loss i) :=
    (extra ad g h v i).either (miss ad g h v i _)
  apply (thin_sum (k:=S (S 1)) ad p e).sub
  rintro x ⟨t,q⟩
  apply Classical.byContradiction
  intro n
  apply q
  apply Real.by_mem
  intro j
  rw [← bit_one,← bit_one,decode_spec]
  exact ⟨fun a => not_not.mp fun y => n ⟨j,.inl ⟨t,a,y⟩⟩,
    fun a => not_not.mp fun y => n ⟨j,.inr ⟨t,y,a⟩⟩⟩

end Reading
end RR.Internal
