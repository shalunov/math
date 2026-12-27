import IU11122QuadState

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

def numerator4 (hf : PathRun V b f) (i : N V) : N V := ⟨V.app f i.val,(hf.1.2 _ i.num).1⟩
def scale4 (hd : Dyadic V d) (i : N V) : N V := hd.width (i+1)*hd.width (i+1)

theorem num_start (hf : PathRun V b f) : numerator4 hf 0 = 1 := N.ext (map_at hf.1 hf.2.1)

theorem num_step (hf : PathRun V b f) (i : N V) :
    (V.mem i.val b ∧ numerator4 hf (i+1) = quad (numerator4 hf i)+1+1) ∨
    (¬ V.mem i.val b ∧ numerator4 hf (i+1) = quad (numerator4 hf i)) := by
  apply four_spec
  obtain ⟨_,a,c,rfl,e,u,t⟩ := hf.2.2 _ i.num
  change FourStep V b i.val (V.app f i.val) (V.app f (i+1).val)
  rw [next_val,map_at hf.1 e,map_at hf.1 u]
  exact t

theorem scale_start (hd : Dyadic V d) : scale4 hd 0 = (1+1)*(1+1) := by
  unfold scale4; rw [hd.step,hd.start]

theorem scale_step (hd : Dyadic V d) (i : N V) :
    scale4 hd (i+1) = quad (scale4 hd i) := by
  unfold scale4 quad
  rw [hd.step (i+1)]
  ring

theorem scale_growth (hd : Dyadic V d) (i : N V) : i < scale4 hd i := by
  have p := hd.pos (i+1)
  exact ((plus_incr i N.one_pos).trans (hd.growth (i+1))).trans_le (by
    simpa [scale4] using (mul_le_mul_of_nonneg_left (ge_one p) p.le))

theorem scale_positive (hd : Dyadic V d) (i : N V) : 0 < scale4 hd i :=
  (N.nonneg _).trans_lt (scale_growth hd i)

def SameBits (V : ZFCModel.{0}) (b c n : V.obj) :=
  ∀ i, V.mem i n → (V.mem i b ↔ V.mem i c)

theorem prefix_num (hf : PathRun V b f) (hg : PathRun V c g) (i : N V)
    (agree : SameBits V b c i.val) : numerator4 hf i = numerator4 hg i := by
  have ind := V.induct (push i.val (push f (V.env g))) (fun z =>
    ¬ V.mem (z 1) (z 0) → ∃ a, V.atPair (z 2) (z 0) a ∧ V.atPair (z 3) (z 0) a) (by int16410)
  have alln : ∀ n, V.mem n V.omega → ¬ V.mem i.val n →
      ∃ a, V.atPair f n a ∧ V.atPair g n a := by
    apply ind
    · exact fun _ => ⟨_,hf.2.1,hg.2.1⟩
    intro n mn ih h
    let a : N V := ⟨n,mn⟩
    have l : a < i := step_le.mp (le_of_not_gt (fun m =>
      h (by change V.mem i.val (V.succ a.val); rw [← next_val a]; exact N.lt.mp m)))
    obtain ⟨k,ef,eg⟩ := ih (fun e => l.not_ge (N.lt.mpr e).le)
    have eq : numerator4 hf a = numerator4 hg a := N.ext ((map_at hf.1 ef).trans (map_at hg.1 eg).symm)
    have eq' : numerator4 hf (a+1) = numerator4 hg (a+1) := by
      have t := agree _ (N.lt.mp l)
      rcases num_step hf a with ⟨m,e⟩|⟨m,e⟩ <;> rcases num_step hg a with ⟨k,r⟩|⟨k,r⟩
      · rw [e,r,eq]
      · exact (k (t.mp m)).elim
      · exact (m (t.mpr k)).elim
      · rw [e,r,eq]
    have u := congrArg Subtype.val eq'
    change V.app f (a+1).val = V.app g (a+1).val at u
    rw [next_val] at u
    have ms := V.laws.infinity.1.2 _ mn
    exact ⟨_,(hf.1.2 _ ms).2,u.symm ▸ (hg.1.2 _ ms).2⟩
  obtain ⟨_,ef,eg⟩ := alln _ i.num (not_self V _)
  exact N.ext ((map_at hf.1 ef).trans (map_at hg.1 eg).symm)

def BandPoint (V : ZFCModel.{0}) (hi : Bool) (d f n q : V.obj) :=
  ∃ m a w D', m = V.succ n ∧ V.atPair f n a ∧ V.atPair d m w ∧ NatMul V.toSets w w D' ∧
    if hi then ∃ a', a' = V.succ a ∧ q = V.ordered a' D' else q = V.ordered a D'

theorem dBandPoint (V : ZFCModel.{0}) (hi : Bool) (d f n q : Nat) :
    V.D (fun s => BandPoint V hi (s d) (s f) (s n) (s q)) := by
  unfold BandPoint
  cases hi <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    repeat' first | apply codeNatMul | apply D.succEq | apply D.orderedEq | apply D.atPair |
      apply D.both | apply D.some

def bandRat (hd : Dyadic V d) (hf : PathRun V b f) (hi : Bool) (i : N V) :=
  frac (if hi then numerator4 hf i+1 else numerator4 hf i) (scale4 hd i)

theorem band_spec (hd : Dyadic V d) (hf : PathRun V b f) (hi : Bool) (i : N V) :
    BandPoint V hi d f i.val q ↔ q = bandRat hd hf hi i := by
  have e : V.atPair d (V.succ i.val) (hd.width (i+1)).val := by
    rw [← next_val]
    exact (hd.map.2 _ (i+1).num).2
  have mul : NatMul V.toSets (hd.width (i+1)).val (hd.width (i+1)).val (scale4 hd i).val :=
    mul_iff.mpr rfl
  constructor
  · rintro ⟨_,a,w,m,rfl,ea,ew,hm,v⟩
    have eq : w = (hd.width (i+1)).val := (map_at hd.map ew).symm.trans (map_at hd.map e)
    subst w
    obtain rfl := (mul_iff (A := hd.width (i+1)) (B := hd.width (i+1))).mp hm
    have eq : a = (numerator4 hf i).val := (map_at hf.1 ea).symm
    subst a
    cases hi
    · exact v
    obtain ⟨_,rfl,rfl⟩ := (show ∃ a', a' = V.succ (numerator4 hf i).val ∧
      q = V.ordered a' (scale4 hd i).val from v)
    unfold bandRat frac; simp only [ite_true,next_val]
  rintro rfl
  refine ⟨_,_,_,_,rfl,(hf.1.2 _ i.num).2,e,mul,?_⟩
  cases hi
  · rfl
  exact ⟨_,next_val (numerator4 hf i),rfl⟩

end
end IU11122
