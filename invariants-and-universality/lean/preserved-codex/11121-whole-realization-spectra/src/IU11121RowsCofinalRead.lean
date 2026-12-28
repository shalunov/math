import IU11121RowsPrefixDecoding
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

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

theorem strict_room (oi : V.Ordinal i) (cf : V.Cofinality V.omegaOne i)
    (sub : V.sub S i) (sm : V.AtMost S V.omega) : ∃ K, V.mem K i ∧ V.sub S K := by
  by_cases ne : ∃ t, V.mem t S
  · obtain ⟨u,mu,h⟩ := onto_of_small sm ne
    have m : V.Map u V.omega i :=
      ⟨mu.1,fun _ j => ⟨sub _ (mu.2 _ j).1,(mu.2 _ j).2⟩⟩
    by_contra no
    apply cf.2.2 _ V.laws.omegaOne_spec.2.1
    refine ⟨u,m,?_⟩
    intro x mx
    by_contra bad
    apply no
    refine ⟨x,mx,?_⟩
    intro t mt
    obtain ⟨n,mn,eq⟩ := h _ mt
    rcases oi.2.2 _ _ mx (sub _ mt) with a|a|a
    · exact (bad ⟨_,mn,.inl (a.trans eq.symm)⟩).elim
    · exact (bad ⟨_,mn,.inr (eq.symm ▸ a)⟩).elim
    exact a
  obtain ⟨u,m,_⟩ := cf.2.1
  exact ⟨_,(m.2 _ V.laws.omegaOne_spec.2.1).1,fun _ j => (ne ⟨_,j⟩).elim⟩

theorem cofinal_limit (oi : V.Ordinal i) (cf : V.Cofinality V.omegaOne i) :
    V.mem V.omega i ∧ ∀ j, V.mem j i → V.mem (V.succ j) i := by
  constructor
  · rcases ord_compare V.omega_ord oi with sub|m
    · obtain ⟨k,mk,h⟩ := strict_room oi cf (fun _ a => a) (sub_bound sub)
      exact (not_self V k (h _ mk)).elim
    exact m
  intro j mj
  obtain ⟨k,mk,bd⟩ := strict_room oi cf (S:=V.singleton j) (fun _ m =>
    ((Forcing.singleton_iff V.laws j _).mp m).symm ▸ mj) (countable_one V j)
  have jk := bd _ ((Forcing.singleton_iff V.laws _ _).mpr rfl)
  rcases ord_compare (internal_succ_ordinal (ord_mem oi mj)) oi with s|a
  · rcases (V.mem_succ _ _).mp (s _ mk) with m|rfl
    · exact (not_self V k ((ord_mem oi mk).1 _ jk _ m)).elim
    exact (not_self V _ jk).elim
  exact a

theorem bounded_signals (oi : V.Ordinal i) (cf : V.Cofinality V.omegaOne i)
    (sub : V.sub S i) (sm : V.AtMost S V.omega) :
    ∃ K, V.mem K i ∧ V.sub S K ∧ V.sub V.two K := by
  have mt : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  obtain ⟨B,mb,h⟩ := countable_pair_union sm (sub_bound (V.omega_ord.1 _ mt))
  obtain ⟨K,mk,bd⟩ := strict_room oi cf (S:=B) (fun _ a =>
    ((h _).mp a).elim (sub _) (oi.1 _ (oi.1 _ (cofinal_limit oi cf).1 _ mt) _)) mb
  exact ⟨K,mk,fun _ a => bd _ ((h _).mpr (.inl a)),fun _ a => bd _ ((h _).mpr (.inr a))⟩

theorem prefix_stream_code [Countable V.obj] (book : ScaleBook D₀)
    (gen : Generic D₀.order G₀) (mi : V.mem i J) (cf : V.Cofinality V.omegaOne i)
    (Q : Presentation (D₀.stages i).forcing)
    (g : Generic (D₀.stages i).forcing (PrefixFilter D₀ G₀ i))
    (alph : StemAlphabet V A)
    {a : (extension Q g).obj} (ma : (extension Q g).Map a
      (extension Q g).omega (extension Q g).two) :
    ∃ K, V.mem K i ∧ ∀ L, TraceAlphabet V K A L → ∃ T, V.mem T L ∧
      ∀ n x, V.mem n V.omega → (DecodeBit D₀ book G₀ T n x ↔
        (extension Q g).app a (check Q g n) = check Q g x) := by
  obtain ⟨w⟩ := window_at D₀ book mi Q
  have oi := ord_mem D₀.ord mi
  obtain ⟨S,sub,sm,h⟩ := w.reader gen g alph (cofinal_limit oi cf).2 ma
  obtain ⟨K,mk,s,b⟩ := bounded_signals oi cf sub sm
  exact ⟨K,mk,h K s b⟩

end
end IU11121.Spectra.FreshRows
