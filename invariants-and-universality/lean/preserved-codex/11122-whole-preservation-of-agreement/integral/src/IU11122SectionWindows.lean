import IU11122FiniteSectionContrast

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {δ α β : V.obj}

theorem window_in_prefix (finite : FiniteSubset V.toSets W V.omega) :
    ∃ k, V.mem k V.omega ∧ V.sub W k := by
  obtain ⟨u,hu⟩ := V.cut (V.power V.omega) (V.env V.omega)
    (fun s => ∃ k, V.mem k (s 1) ∧ V.sub (s 0) k)
    (by repeat' first | apply D.sub | apply D.atom | apply D.both | apply D.some)
  have rule (w) : V.mem w u ↔ V.mem w (V.power V.omega) ∧ ∃ k, V.mem k V.omega ∧ V.sub w k := hu w
  have add (w k) (mk : V.mem k V.omega) (sk : V.sub w k) : V.mem w u :=
    (rule _).mpr ⟨(V.laws.power_spec _ _).mpr (fun _ m => V.omega_ord.1 _ mk _ (sk _ m)),_,mk,sk⟩
  apply ((rule _).mp (finite_induction u (add _ _ V.laws.infinity.1.1 (fun _ m => m)) _ finite)).2
  intro t i _ mi _ mt
  obtain ⟨k,mk,sk⟩ := ((rule _).mp mt).2
  have next (l) (ml : V.mem l V.omega) (sl : V.sub k l) (il : V.mem i l ∨ i=l) :
      V.mem (V.adjoin t i) u := by
    refine add _ _ (V.laws.infinity.1.2 _ ml) ?_
    intro x mx
    apply (V.mem_succ _ _).mpr
    rcases (V.adjoin_iff _ _ _).mp mx with m|rfl
    · exact .inl (sl _ (sk _ m))
    exact il
  rcases V.omega_ord.2.2 _ _ mi mk with eq|lt|gt
  · exact next _ mk (fun _ m => m) (.inr eq)
  · exact next _ mk (fun _ m => m) (.inl lt)
  exact next _ mi (V.omega_ord.2.1 _ mi _ gt) (.inr rfl)

def PrefixHit (V : ZFCModel.{0}) (b μ a f q H l n r z k : V.obj) :=
  ∃ w, V.mem w l ∧ (V.sub w k ∧ WindowCharge V b μ a f w r) ∧ WindowActive V q H n z w

theorem dPrefixHit (V : ZFCModel.{0}) (b μ a f q H l n r z k : Nat) :
    V.D (fun s => PrefixHit V (s b) (s μ) (s a) (s f) (s q) (s H) (s l) (s n) (s r) (s z) (s k)) := by
  unfold PrefixHit
  repeat' first | apply dWindowCharge | apply dWindowActive | apply D.sub | apply D.atom | apply D.both | apply D.some

theorem obs_prefix_hit (rc : Rays V S c) (book : OpenBook V S c J H)
    (rq : RecipeQueries V J I T q) (en : Enumerated V l) (b μ a f n r k : V.obj) :
    Observed V S c (fun z => PrefixHit V b μ a f q H l n r z k) := by
  let R : GroundRelation V := fun s W z =>
    (V.sub W (s 8) ∧ WindowCharge V (s 0) (s 1) (s 2) (s 3) W (s 4)) ∧ WindowActive V (s 5) (s 6) (s 7) z W
  have dr : InternallyCodedRelation V R := fun idx W z =>
    ((D.sub V W (idx 8)).both (dWindowCharge V (idx 0) (idx 1) (idx 2) (idx 3) W (idx 4))).both
      (dWindowActive V (idx 5) (idx 6) (idx 7) z W)
  exact obs_some rc.1 en dr (push b (push μ (push a (push f (push r (push q (push H (push n (V.env k)))))))))
    fun W _ => obs_and rc.1 (obs_const rc.1 (V.sub W k ∧ WindowCharge V b μ a f W r))
      (obs_active_window rc book rq n W)

end
end IU11122
