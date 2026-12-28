import IU11121RowsEventualCoordinate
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

theorem countable_pair_union (sa : V.AtMost A V.omega) (sb : V.AtMost B V.omega) :
    ∃ U, V.AtMost U V.omega ∧ ∀ x, V.mem x U ↔ V.mem x A ∨ V.mem x B := by
  let U := V.sUnion (V.pair A B)
  have un (x) : V.mem x U ↔ V.mem x A ∨ V.mem x B := by
    unfold U
    rw [V.laws.union_spec]
    constructor
    · rintro ⟨y,m,xy⟩
      rcases (V.laws.pair_spec _ _ _).mp m with rfl|rfl
      · exact .inl xy
      exact .inr xy
    rintro (m|m)
    · exact ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),m⟩
    exact ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),m⟩
  refine ⟨U,?_,un⟩
  obtain ⟨R,h⟩ := V.relate V.two U (push A (push B (V.env V.empty)))
    (fun z => (z 0 = z 4 → V.mem (z 1) (z 2)) ∧ (z 0 ≠ z 4 → V.mem (z 1) (z 3))) (by sets16410)
  have mt : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  apply cover_bound (r:=R) ⟨V.omega_card,.inl rfl⟩ (sub_bound (V.omega_ord.1 _ mt))
  · intro x m
    rcases (un x).mp m with a|b
    · have l := (two_iff V.laws V.empty).mpr (.inl rfl)
      exact ⟨_,l,(h.2 _ _ l m).mpr ⟨fun _ => a,fun e => (e rfl).elim⟩⟩
    have l := (two_iff V.laws V.one).mpr (.inr rfl)
    exact ⟨_,l,(h.2 _ _ l m).mpr ⟨fun e => (V.succ_ne _ e).elim,fun _ => b⟩⟩
  intro i mi X hx
  by_cases e : i = V.empty
  · refine ZFCModel.trans (sub_bound ?_) sa
    intro x m
    obtain ⟨u,r⟩ := (hx _).mp m
    exact ((h.2 _ _ mi u).mp r).1 e
  refine ZFCModel.trans (sub_bound ?_) sb
  intro x m
  obtain ⟨u,r⟩ := (hx _).mp m
  exact ((h.2 _ _ mi u).mp r).2 e

def RunRange (V : ZFCModel.{0}) (f F : V.obj) :=
  ∀ p, V.mem p F ↔ ∃ n : Iℕ V, p = V.app f n.val

theorem IterationRun.range (run : IterationRun D₀ book f) :
    ∃ F, V.AtMost F V.omega ∧ RunRange V f F := by
  obtain ⟨X,mf⟩ := run.1
  obtain ⟨F,hF⟩ := V.cut X (push f (V.env V.omega))
    (fun z => ∃ n, V.mem n (z 2) ∧ V.atPair (z 1) n (z 0)) (by sets16410)
  have rangeF : RunRange V f F := by
    intro p
    constructor
    · intro mp
      obtain ⟨n,mn,v⟩ := ((hF _).mp mp).2
      exact ⟨⟨n,mn⟩,(map_at mf v).symm⟩
    rintro ⟨n,rfl⟩
    exact (hF _).mpr ⟨(mf.2 _ n.num).1,_,n.num,(mf.2 _ n.num).2⟩
  refine ⟨F,image_small mf (V.refl_bound _) ?_,rangeF⟩
  intro p mp
  obtain ⟨n,rfl⟩ := (rangeF _).mp mp
  exact ⟨_,n.num,rfl⟩

end
end IU11121.Spectra.FreshRows
