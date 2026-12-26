import L821Lookup

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

theorem IFun.acceptance {p : X → IP M} {n : X → ℕ} {s : List ℕ → ℕ}
    {b : ℕ → ℕ} (h : IFun z s) (hb : playIn M b) (a : IFun z p) (c : IFun z n) :
    IFun z (fun x => (accepted (firstGame s) b (p x).val (n x)).card) := by
  classical
  let S (x : X) := (accepted (firstGame s) b (p x).val (n x)).image List.ofFn
  let w := IFun.snd z X Word
  obtain ⟨f,ff,e⟩ := IFun.padding z
  have u := (w.wlen.equal ((a.widthOf c).up Word)).and
    (h.verifies hb (a.up Word) (ff.comp w) (c.up Word))
  have r : IPred z (fun t : X × Word => t.2 ∈ S t.1) := by
    refine u.congr ?_
    rintro ⟨x,v⟩
    change v.length = width (p x).val (n x) ∧
        testPrefix (firstGame s) b (p x).val (n x) (f v).val ↔ v ∈ S x
    rw [e,Finset.mem_image]
    constructor
    · rintro ⟨l,r⟩
      have eq : ∃ t : Fin (width (p x).val (n x)) → Bool, List.ofFn t = v := by
        rw [← l]
        exact ⟨v.get,List.ofFn_get _⟩
      obtain ⟨t,rfl⟩ := eq
      rw [pad_ofFn] at r
      exact ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,rfl⟩
    · rintro ⟨t,m,rfl⟩
      rw [pad_ofFn]
      exact ⟨List.length_ofFn,(Finset.mem_filter.mp m).2⟩
  exact (IPred.count (S:=S) r).congr fun _ => Finset.card_image_of_injective _ List.ofFn_injective

theorem tree_resident (z : ZFModel M) {s : List ℕ → ℕ} (h : strategyCode s ∈ M)
    {b : ℕ → ℕ} (hb : playIn M b) (k : ℕ) :
    tableTree (firstGame s) (scale b) ((2⁻¹ : ℝ≥0∞)^k) ∈ M := by
  let w := IFun.id z (List ℕ)
  obtain ⟨p,a,e⟩ := IFun.stream (f:=zeroGet)
    ((IFun.fst z (List ℕ) ℕ).nth (IFun.snd z (List ℕ) ℕ))
  have r := (a.widthOf w.len).pow2.le
    (((IFun.strat z h).acceptance hb a w.len).mul (IFun.const z (List ℕ) (2^k : ℕ)))
  have u : IPred z (atLevel (firstGame s) b k) := by
    refine r.congr fun v => ?_
    rw [e]; exact Iff.rfl
  convert u.mem using 1
  refine ZFSet.ext fun t => ?_
  constructor
  · intro q
    obtain ⟨v,rfl⟩ := tableTree_words _ _ _ _ q
    exact (in_pool (M:=M) (x:=v)).mpr ((level_iff _ _ _ _).mpr q)
  · intro q
    obtain ⟨⟨v,l⟩,rfl⟩ := mem_range.mp q
    exact (level_iff _ _ _ v).mp l

theorem positive_code (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ} {s : List ℕ → ℕ}
    (hb : playIn M b) (h : strategyCode s ∈ M) (w : IWins M R A b s) :
    ∃ p, playIn M p ∧ IsCompact (plot (firstGame s) (scale b) p) ∧
      fairHaar (plot (firstGame s) (scale b) p) ≠ 0 :=
  positive_internal_plot z (fun _ => pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp)))
    (finite_avoidance z h w) (tree_resident z h hb)

theorem plot_valid (z : ZFModel M) {R : Z} {A : Basis} {b : ℕ → ℕ} {s : List ℕ → ℕ}
    (h : strategyCode s ∈ M) (w : IWins M R A b s)
    {p : ℕ → ℕ} (hp : playIn M p) {x : Tape} (hx : realIn M x)
    (e : x ∈ plot (firstGame s) (scale b) p) :
    x ∉ basicOpen A ∧ holds R x (secondTape (firstGame s) (decodedBans p x)) ∧
      realIn M (secondTape (firstGame s) (decodedBans p x)) := by
  obtain ⟨l,r⟩ := plot_iff.mp e
  have q : playIn M (fun i => banName (decodedBans p x i)) :=
    (((IFun.const z ℕ (⟨p,hp⟩ : IP M)).answer
      (IFun.const z ℕ (⟨x,hx⟩ : IC M)) (IFun.id z ℕ)).canonical).play
  have a := first_correct z h w q l
  rw [← r] at a
  have f := ((IFun.strat z h).plotY (IFun.const z ℕ (⟨p,hp⟩ : IP M))
    (IFun.const z ℕ (⟨x,hx⟩ : IC M)) (IFun.id z ℕ))
  exact ⟨a.1,a.2.1,IPred.tape (f:=secondTape (firstGame s) (decodedBans p x)) f⟩

end IU821Internal

