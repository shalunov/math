import IU11122InverseRatio

set_option maxHeartbeats 10000000
set_option maxRecDepth 3600
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L : N V}

/-- A first-order presentation using only the actual graphs of natural sum
and ratio. -/
def RawRise (V : ZFCModel.{0}) (s u : V.obj) :=
  ∃ a b q v d l, Ratio V.toSets q a b ∧
    NatAdd V.toSets b a v ∧ NatAdd V.toSets v v d ∧ NatAdd V.toSets v a l ∧
    ((s = V.ordered V.empty q ∧ u = V.ordered l d) ∨
     (a ≠ V.empty ∧ s = V.ordered V.one q ∧ u = V.ordered b d))

theorem dRawRise (V : ZFCModel.{0}) (s u : Nat) :
    V.D (fun z => RawRise V (z s) (z u)) := by
  unfold RawRise Ratio
  cellCode V <;> exact 0

theorem rawRise_iff : RawRise V s u ↔ Rise V s u := by
  constructor
  · rintro ⟨a,b,q,v,d,l,⟨ma,mb,hb,rfl⟩,av,ad,al,side⟩
    let A : N V := ⟨a,ma⟩
    let B : N V := ⟨b,mb⟩
    obtain rfl := (add_iff (A := B) (B := A)).mp av
    obtain rfl := (add_iff (A := B+A) (B := B+A)).mp ad
    obtain rfl := (add_iff (A := B+A) (B := A)).mp al
    exact ⟨A,B,N.pos.mpr hb,side.imp id (fun e => ⟨N.pos.mpr e.1,e.2⟩)⟩
  rintro ⟨a,b,hb,h⟩
  refine ⟨_,_,_,_,_,_,ratio a hb,plus_spec b a,plus_spec _ (b+a),plus_spec _ a,?_⟩
  exact h.imp id (fun e => ⟨N.pos.mp e.1,e.2⟩)

theorem dRise (V : ZFCModel.{0}) (s u : Nat) :
    V.D (fun z => Rise V (z s) (z u)) :=
  (dRawRise V s u).congr fun _ => rawRise_iff

theorem dBridge (V : ZFCModel.{0}) (s q : Nat) :
    V.D (fun z => Bridge V (z s) (z q)) := by
  unfold Bridge SameRatio
  repeat' first | apply dRise | apply dRat | apply dLt | apply D.both | apply D.some |
    apply D.every | apply D.imp | apply D.iff

theorem signed_pool (V : ZFCModel.{0}) : ∃ S, ∀ s, V.mem s S ↔ SignedQ V s := by
  obtain ⟨P,hP⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,hT⟩ := V.cartesian V.two P
  obtain ⟨S,hS⟩ := V.cut T (V.env V.empty) (fun z => ∃ u, Rise V (z 0) u)
    (by apply D.some; exact dRise V 1 0)
  refine ⟨S,fun s => (hS s).trans ⟨fun ⟨_,_,h⟩ => h.valid.1,fun h => ⟨?_,h.rise⟩⟩⟩
  obtain ⟨a,b,_,rfl|⟨_,rfl⟩⟩ := h
  · exact (hT _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inl rfl),
      (hP _).mpr ⟨_,_,a.num,b.num,rfl⟩,rfl⟩
  exact (hT _).mpr ⟨_,_,(two_iff V.laws _).mpr (.inr rfl),
    (hP _).mpr ⟨_,_,a.num,b.num,rfl⟩,rfl⟩

def Thresholds (V : ZFCModel.{0}) (R : V.obj) :=
  ∀ s q, V.atPair R s q ↔ Bridge V s q

theorem make_thresholds (V : ZFCModel.{0}) : ∃ R, Thresholds V R := by
  obtain ⟨S,hS⟩ := signed_pool V
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨R,hR⟩ := V.relate S Q (V.env V.empty)
    (fun z => Bridge V (z 0) (z 1)) (dBridge V 0 1)
  refine ⟨R,fun s q => ⟨fun h => ?_,fun br =>
    (hR.2 s q ((hS _).mpr br.valid.1) ((hQ _).mpr br.valid.2.1)).mpr br⟩⟩
  obtain ⟨a,b,ha,hb,e⟩ := hR.1 _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact (hR.2 _ _ ha hb).mp h

def Phi (V : ZFCModel.{0}) (x y : V.obj) :=
  ∀ q, V.mem q y ↔ ∃ s, V.mem s x ∧ Bridge V s q

def Psi (V : ZFCModel.{0}) (y x : V.obj) :=
  ∀ s, V.mem s x ↔ ∃ q, V.mem q y ∧ Bridge V s q

theorem dPhi (V : ZFCModel.{0}) (x y : Nat) :
    V.D (fun z => Phi V (z x) (z y)) := by
  unfold Phi
  repeat' first | apply dBridge | apply D.atom | apply D.every | apply D.iff | apply D.some |
    apply D.both

theorem dPsi (V : ZFCModel.{0}) (y x : Nat) :
    V.D (fun z => Psi V (z y) (z x)) := by
  unfold Psi
  repeat' first | apply dBridge | apply D.atom | apply D.every | apply D.iff | apply D.some |
    apply D.both

theorem make_phi (V : ZFCModel.{0}) (x : V.obj) : ∃ y, Phi V x y := by
  obtain ⟨Q,_,hQ,_,_⟩ := ratio_codes V
  obtain ⟨y,hy⟩ := V.cut Q (V.env x)
    (fun z => ∃ s, V.mem s (z 1) ∧ Bridge V s (z 0))
    (by apply D.some; exact (D.atom V 0 2).both (dBridge V 0 1))
  exact ⟨y,fun q => (hy q).trans (and_iff_right_of_imp
    fun ⟨_,_,b⟩ => (hQ _).mpr b.valid.2.1)⟩

theorem make_psi (V : ZFCModel.{0}) (y : V.obj) : ∃ x, Psi V y x := by
  obtain ⟨S,hS⟩ := signed_pool V
  obtain ⟨x,hx⟩ := V.cut S (V.env y)
    (fun z => ∃ q, V.mem q (z 1) ∧ Bridge V (z 0) q)
    (by apply D.some; exact (D.atom V 0 2).both (dBridge V 1 0))
  exact ⟨x,fun s => (hx s).trans (and_iff_right_of_imp
    fun ⟨_,_,b⟩ => (hS _).mpr b.valid.1)⟩

end
end IU11122
