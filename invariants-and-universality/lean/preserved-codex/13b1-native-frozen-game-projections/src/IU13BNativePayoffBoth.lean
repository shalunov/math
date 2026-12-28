import IU13BNativePayoffSignedScan
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

private def payFive (a b f p z : V.obj) (i : Fin 5) : V.obj :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => f
  | 3 => p
  | _ => z

private theorem payFive_real {a b f p z : V.obj} (ha : real V a) (hb : real V b) (hf : real V f)
    (hp : real V p) (hz : real V z) : ∀ i, real V (payFive a b f p z i) := by
  rintro ⟨(_|_|_|_|_|i),hi⟩ <;> simp [payFive, ha, hb, hf, hp, hz]

def NativePayoffBlock (V : ZFCModel.{0}) (yes : Bool)
    (π WL WR WB HL HB HE R S x e u v : V.obj) :=
  ∃ Z : Fin 5 → V.obj, (∀ i, real V (Z i)) ∧ ∃ i, V.mem i V.omega ∧
    ∀ q, real V q → NativeSignedPayoffMatrix V yes π WL WR WB HL HB HE R S x e u v
      (Z 0) (Z 1) (Z 2) (Z 3) (Z 4) i q

theorem native_outcomes_block {π F d k WL WR WB HL HB HE R S Q x e u v : V.obj}
    (grid : Grid V π) (out : Outcomes V F d k R S Q)
    (hx : real V x) (he : real V e) (hu : real V u) (hv : real V v)
    (hr : ∀ b c, V.Map b V.omega V.omega →
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π c i j ↔ V.atPair b i j)) →
      (NativeBitPath V π WL WR WB x c ↔ pathCheck V F d x b))
    (hit : ∀ R a b p q P Q,
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π p i j ↔ V.atPair P i j)) →
      (∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π q i j ↔ V.atPair Q i j)) →
      (NativeNumericHit V π HL HB HE R a b p q ↔ Hit V V.omega k R a b P Q)) :
    (V.atPair Q (V.ordered x e) (V.ordered u v) ↔ NativePayoffBlock V true π WL WR WB HL HB HE R S x e u v) ∧
    (¬V.atPair Q (V.ordered x e) (V.ordered u v) ↔ NativePayoffBlock V false π WL WR WB HL HB HE R S x e u v) := by
  classical
  have empty : real V V.empty := (V.laws.power_spec _ _).mpr (fun y h => (V.laws.empty_spec y h).elim)
  have a := out x e u v hx he hu hv
  have yes := native_play_iff_code (R := R) (S := S) (e := e) (u := u) (v := v) grid hr hit
  have no := native_play_iff_code (R := S) (S := R) (e := e) (u := u) (v := v) grid hr hit
  refine ⟨a.1.trans ?_,a.2.trans ?_⟩
  · constructor
    · rintro ⟨u,v,play⟩
      obtain ⟨a,b,f,p,z,i,ar,br,fr,pr,zr,iw,w,h⟩ := yes.mp play
      exact ⟨payFive a b f p z,payFive_real ar br fr pr zr,i,iw,
        fun q qr => ⟨u,v,w,h q qr⟩⟩
    · rintro ⟨Z,zr,i,iw,h⟩
      have e := h V.empty empty
      exact ⟨e.1,e.2.1,yes.mpr ⟨_,_,_,_,_,i,zr 0,zr 1,zr 2,zr 3,zr 4,iw,e.2.2.1,
        fun q qr => (h q qr).2.2.2⟩⟩
  · have easy (w : ¬V.sub u e ∨ ¬V.sub v e ∨ Stops V e) :
        NativePayoffBlock V false π WL WR WB HL HB HE R S x e u v :=
      ⟨fun _ => V.empty,fun _ => empty,V.empty,V.laws.infinity.1.1,fun _ _ =>
        w.elim Or.inl (fun h => .inr (h.elim Or.inl (fun g => .inr (.inl g))))⟩
    constructor
    · rintro (u|v|st|play)
      · exact easy (.inl u)
      · exact easy (.inr (.inl v))
      · exact easy (.inr (.inr st))
      · obtain ⟨a,b,f,p,z,i,ar,br,fr,pr,zr,iw,w,h⟩ := no.mp play
        exact ⟨payFive a b f p z,payFive_real ar br fr pr zr,i,iw,
          fun q qr => .inr (.inr (.inr ⟨w,h q qr⟩))⟩
    · rintro ⟨Z,zr,i,iw,h⟩
      by_cases a : V.sub u e
      · by_cases b : V.sub v e
        · by_cases s : Stops V e
          · exact .inr (.inr (.inl s))
          have hold (q : V.obj) (qr : real V q) : NativePlayWitness V π e u v (Z 0) (Z 1) (Z 2) (Z 3) (Z 4) ∧
              NativePlayUniversal V π WL WR WB HL HB HE S R x (Z 0) (Z 1) (Z 3) (Z 4) i q := by
            rcases h q qr with u'|v'|s'|w
            · exact (u' a).elim
            · exact (v' b).elim
            · exact (s s').elim
            · exact w
          exact .inr (.inr (.inr (no.mpr ⟨_,_,_,_,_,i,zr 0,zr 1,zr 2,zr 3,zr 4,iw,
            (hold _ empty).1,fun q qr => (hold q qr).2⟩)))
        · exact .inr (.inl b)
      · exact .inl a

end IU13B1.Skipped
