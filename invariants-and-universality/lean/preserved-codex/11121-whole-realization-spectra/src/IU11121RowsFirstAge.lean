import IU11121RowsScheduledSequence
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

def HasAge (V : ZFCModel.{0}) (f i n k : V.obj) :=
  ∃ p F h a S B, V.atPair f n (stageRecord V p F h a S B) ∧ V.atPair h i k

theorem ageD (V : ZFCModel.{0}) (f i n k : ℕ) :
    V.D (fun z => HasAge V (z f) (z i) (z n) (z k)) := by
  unfold HasAge
  repeat' first | apply recordPairD | apply D.atPair | apply D.some | apply D.both

theorem Schedule.age (sc : Schedule D₀ book r X V.omega f)
    (e : EntryData D₀ book r X f n p F h a S B) :
    HasAge V f i n k ↔ V.atPair h i k := by
  constructor
  · rintro ⟨_,_,_,_,_,_,m,t⟩
    rw [← (sc.unique m e.entry).2.2.1]
    exact t
  exact fun t => ⟨_,_,_,_,_,_,e.entry,t⟩

theorem EntryData.previous (e : EntryData D₀ book r X f α.val p F h a S B)
    (m : V.mem i F) : ∃ a : Iℕ V, α = a + 1 := by
  rcases eq_or_lt_of_le (ProductSpace.N.nonneg α) with h|pos
  · rw [e.start (congrArg Subtype.val h.symm)] at m
    exact (V.laws.empty_spec _ m).elim
  obtain ⟨b,h⟩ := internal_gap (ge_one pos)
  exact ⟨b,h.trans (add_comm _ _)⟩

theorem Schedule.first_age (sc : Schedule D₀ book r X V.omega f)
    (e : EntryData D₀ book r X f α.val p F h a S B)
    (m : Dom V.toSets p i) : ∃ b : Iℕ V, HasAge V f i b.val V.empty := by
  obtain ⟨A,rd⟩ := V.cut V.omega (push f (V.env i))
    (fun z => ∃ k, HasAge V (z 1) (z 2) (z 0) k) (by apply D.some; apply ageD)
  obtain ⟨my,y⟩ := e.listed.2.1.2 i ((e.listed.1 i).mpr m)
  let a' : Iℕ V := ⟨_,my⟩
  let n := α + a' + 1
  have big : α + a' < n := lt_add_of_pos_right _ ProductSpace.N.one_pos
  obtain ⟨_,_,_,_,_,_,u⟩ := sc.entry n.num
  have mi := u.queued _ _ _ _ _ _ _ (ProductSpace.N.lt.mp (lt_of_le_of_lt
      (le_add_of_nonneg_right (ProductSpace.N.nonneg a')) big)) e.entry _ _ y
    (ProductSpace.N.lt.mp (lt_of_le_of_lt (le_add_of_nonneg_left (ProductSpace.N.nonneg α)) big))
  have mem := (rd _).mpr ⟨n.num,_,(sc.age u).mpr (u.ages.2 _ mi).2⟩
  obtain ⟨b,mb,least⟩ := V.laws.foundation A (nonempty_set mem)
  obtain ⟨nb,k,hk⟩ := (rd _).mp mb
  let β : Iℕ V := ⟨b,nb⟩
  obtain ⟨_,_,_,_,_,_,v⟩ := sc.entry β.num
  have m' := (pair_domain v.ages ((sc.age v).mp hk)).1
  obtain ⟨c,hc⟩ := EntryData.previous (α:=β) v m'
  obtain ⟨_,_,_,_,_,_,w⟩ := sc.entry c.num
  have lt : c < β := hc.symm ▸ lt_add_of_pos_right _ ProductSpace.N.one_pos
  have ages := ((v.prior _ _ _ _ _ _ _ (ProductSpace.N.lt.mp lt) w.entry).2
    ((congrArg Subtype.val hc).trans (next_val c))).1
  exact ⟨β,(sc.age v).mpr (ages.2.2 i m' fun t =>
    least _ (ProductSpace.N.lt.mp lt) ((rd _).mpr ⟨c.num,_,(sc.age w).mpr
      (w.ages.2 i t).2⟩))⟩

end
end IU11121.Spectra.FreshRows
