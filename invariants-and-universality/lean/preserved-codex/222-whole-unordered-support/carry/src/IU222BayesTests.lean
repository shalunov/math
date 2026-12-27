import IU222Refinement
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y W : Real M → Real M}
  {I T : N M → Real M → Prop} {i j w v a b c d e f : N M}

def BothTests (I T : N M → Real M → Prop) (z : N M) (r : Real M) :=
  I (lo z) r ∧ T (hi z) r

theorem bothTestsD (u : ChoiceDef M I) (t : ChoiceDef M T) : ChoiceDef M (BothTests I T) :=
  fun z r => (u z.lo r).and (t z.hi r)

def Prob (P : Real M → Prop) (X Y : Real M → Real M) (T : N M → Real M → Prop)
    (i w a b : N M) (r : Real M) :=
  EventuallyAbove P X Y T i w a b (Y r)

theorem probD (p : Region M P) (x : SignalD M X) (y : SignalD M Y) (t : ChoiceDef M T)
    (i w a b : N M) : Region M (Prob P X Y T i w a b) :=
  fun r => aboveD p x y t (Num.const _) (Num.const _) (Num.const _) (Num.const _) (y r)

def Branch (P : Real M → Prop) (X Y W : Real M → Real M) (I : N M → Real M → Prop)
    (i w v : N M) :=
  Refinement (History P X w) (History P X v) (I i) Y W

def ProductHigh (P : Real M → Prop) (X Y W : Real M → Real M)
    (I T : N M → Real M → Prop) (i j w v a b c d e f : N M) (r : Real M) :=
  History P X w r ∧ I i r ∧ Prob P X Y I i w a b r ∧
    Prob P X W T j v c d r ∧ ¬Prob P X Y (BothTests I T) (cp i j) w e f r

def ProductLow (P : Real M → Prop) (X Y W : Real M → Real M)
    (I T : N M → Real M → Prop) (i j w v a b c d e f : N M) (r : Real M) :=
  History P X w r ∧ I i r ∧ ¬Prob P X Y I i w a b r ∧
    ¬Prob P X W T j v c d r ∧ Prob P X Y (BothTests I T) (cp i j) w e f r

theorem product_high_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T)
    (h : Branch P X Y W I i w v) (j : N M)
    (g : weighted (weighted b d) e < weighted (weighted a c) f) :
    Vanishes (ProductHigh P X Y W I T i j w v a b c d e f) := by
  let L := fun r => Prob P X Y I i w a b r ∧
    ¬Prob P X Y (BothTests I T) (cp i j) w e f r
  let U := Prob P X W T j v c d
  let B := Restriction (History P X w) (I i) Y L U
  have s : Region M (I i) := fun r => u (Num.const _) r
  have q : Region M B := restrictedD (fun r => histD p x (Num.const w) r) s y
    (fun r => (probD p x y u i w a b r).and
      (probD p x y (bothTestsD u t) (cp i j) w e f r).neg) (probD p x z t _ _ _ _)
  have l : ReadsOn (History P X w) Y L := by
    intro r s _ _ m; simp only [L,Prob,m]
  have k : ReadsOn (History P X v) W U := by
    intro r s _ _ m; simp only [U,Prob,m]
  have q' : Region M (fun r => B r ∧ I i r) := fun r => (q r).and (s r)
  have q'' : Region M (fun r => (B r ∧ I i r) ∧ T j r) :=
    fun r => (q' r).and (t (Num.const _) r)
  have l₁ := posterior_lower ad p x y u q (restricted_left l _ _) (i:=i) (a:=a) (b:=b)
    (fun _ m => m.2.1.1)
  have l₂ := posterior_lower ad p x z t q' (restricted_right h l U) (i:=j) (a:=c) (b:=d)
    (fun r m => m.1.2.2 r m.1.1 m.2 rfl)
  have l₃ := posterior_upper ad p x y (bothTestsD u t) q (restricted_left l _ _)
    (i:=cp i j) (a:=e) (b:=f) (fun _ m => m.2.1.2)
  simp only [BothTests,lo_cp,hi_cp,← and_assoc] at l₃
  intro m
  exact (squeeze_null q q'' (mass_chain q q'' l₁ l₂) l₃ g m).sub fun _ r =>
    restricted_in h k r.1 r.2.1 ⟨r.2.2.1,r.2.2.2.2⟩ r.2.2.2.1

theorem product_low_null (ad : AD M) (p : Region M P) (x : SignalD M X)
    (y : SignalD M Y) (z : SignalD M W) (u : ChoiceDef M I) (t : ChoiceDef M T)
    (h : Branch P X Y W I i w v) (j : N M)
    (g : weighted (weighted a c) f < weighted (weighted b d) e) :
    Vanishes (ProductLow P X Y W I T i j w v a b c d e f) := by
  let L := fun r => ¬Prob P X Y I i w a b r ∧
    Prob P X Y (BothTests I T) (cp i j) w e f r
  let U := fun r => ¬Prob P X W T j v c d r
  let B := Restriction (History P X w) (I i) Y L U
  have s : Region M (I i) := fun r => u (Num.const _) r
  have q : Region M B := restrictedD (fun r => histD p x (Num.const w) r) s y
    (fun r => (probD p x y u i w a b r).neg.and
      (probD p x y (bothTestsD u t) (cp i j) w e f r)) (fun r => (probD p x z t j v c d r).neg)
  have l : ReadsOn (History P X w) Y L := by
    intro r s _ _ m; simp only [L,Prob,m]
  have k : ReadsOn (History P X v) W U := by
    intro r s _ _ m; simp only [U,Prob,m]
  have q' : Region M (fun r => B r ∧ I i r) := fun r => (q r).and (s r)
  have q'' : Region M (fun r => (B r ∧ I i r) ∧ T j r) :=
    fun r => (q' r).and (t (Num.const _) r)
  have l₁ := posterior_upper ad p x y u q (restricted_left l _ _) (i:=i) (a:=a) (b:=b)
    (fun _ m => m.2.1.1)
  have l₂ := posterior_upper ad p x z t q' (restricted_right h l U) (i:=j) (a:=c) (b:=d)
    (fun r m => m.1.2.2 r m.1.1 m.2 rfl)
  have l₃ := posterior_lower ad p x y (bothTestsD u t) q (restricted_left l _ _)
    (i:=cp i j) (a:=e) (b:=f) (fun _ m => m.2.1.2)
  simp only [BothTests,lo_cp,hi_cp,← and_assoc] at l₃
  rw [wt_comm a c,wt_comm b d,wt_comm _ f,wt_comm _ e] at g
  intro m
  exact (squeeze_null q q'' l₃ (mass_chain q'' q l₂ l₁) g m).sub fun _ r =>
    restricted_in h k r.1 r.2.1 ⟨r.2.2.1,r.2.2.2.2⟩ r.2.2.2.1

end IU222FO.Decode
