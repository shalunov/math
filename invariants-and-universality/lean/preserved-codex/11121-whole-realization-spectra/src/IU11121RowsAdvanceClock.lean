import IU11121RowsScheduleEntry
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

theorem EntryData.ready (sc : Schedule D₀ book r X t f) (mn : V.mem n V.omega)
    (ot : V.Ordinal t) (data : EntryData D₀ book r X f n p F h a S B)
    (ages : Ages V F h F₁ h₁) (sf : V.sub F₁ S) (m : V.mem i F₁) :
    ReadyIndex D₀ book h₁ p i := by
  by_cases old : V.mem i F
  · let l : Iℕ V := ⟨n,mn⟩
    rcases eq_or_lt_of_le (ProductSpace.N.nonneg l) with e|pos
    · rw [data.start (congrArg Subtype.val e.symm)] at old
      exact (V.laws.empty_spec _ old).elim
    obtain ⟨b,eq⟩ := internal_gap (ge_one pos)
    rw [add_comm] at eq
    have sn : n = V.succ b.val := (congrArg Subtype.val eq).trans (next_val b)
    have bm : V.mem b.val n := sn.symm ▸ (V.mem_succ _ _).mpr (.inr rfl)
    obtain ⟨_,mf⟩ := sc.1
    have mt := (pair_domain mf data.entry).1
    have mb := ot.1 _ mt _ bm
    obtain ⟨p',F',h',a',S',B',prev⟩ := sc.entry mb
    have step := ((data.prior _ _ _ _ _ _ _ bm prev.entry).2 sn).2
    exact advance_index (step i old) data.ages ages
  exact start_index book (data.inside _ (sf _ m)) ((data.listed.1 _).mp (sf _ m))
    (ages.2.2 _ m old)

theorem scheduled_front (mn : V.mem n V.omega)
    (sc : Schedule D₀ book r X (V.succ n) f)
    (last : EntryData D₀ book r X f n p F h a S B) :
    ∃ F₁ h₁, V.sub F₁ S ∧ V.Map h₁ F₁ V.omega ∧ FiniteSet V F₁ ∧
      Queued V f (V.succ n) F₁ ∧ Ages V F h F₁ h₁ ∧
      ∀ i, V.mem i F₁ → ReadyIndex D₀ book h₁ p i := by
  have li : ListedRows V f (V.succ n) S := by
    intro l ml
    obtain ⟨t,U,k,b,Y,G,data⟩ := sc.entry ml
    refine ⟨t,U,k,b,Y,G,data.entry,data.listed,?_⟩
    rcases (V.mem_succ _ _).mp ml with lt|rfl
    · have le := (last.prior _ _ _ _ _ _ _ lt data.entry).1
      exact fun i m => (last.listed.1 _).mpr (le.2.2.1 _ ((data.listed.1 _).mp m))
    have eq := (sc.unique data.entry last.entry).2.2.2.2.1
    exact fun _ m => eq ▸ m
  obtain ⟨_,mf⟩ := sc.1
  obtain ⟨T,st,fin,queue⟩ := queued_finite mf (V.laws.infinity.1.2 _ mn) li
  obtain ⟨U,fu,sub₀,sub₁⟩ := finite_join (show FiniteSubset V.toSets F S from
    ⟨last.active,last.small⟩) (show FiniteSubset V.toSets T S from ⟨st,fin⟩)
  obtain ⟨g,mg,age⟩ := update_ages last.ages sub₀
  refine ⟨U,g,fu.1,mg,fu.2,?_,age,fun _ m => last.ready sc mn (ord_mem V.omega_ord (V.laws.infinity.1.2 _ mn)) age fu.1 m⟩
  exact fun _ _ _ _ _ _ _ k _ _ x y => sub₁ _ (queue _ _ _ _ _ _ _ k _ _ x y)

end
end IU11121.Spectra.FreshRows
