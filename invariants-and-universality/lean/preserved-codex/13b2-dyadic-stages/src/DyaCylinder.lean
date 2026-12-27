import DyaFinite
/-! A term is a full finite truth table at the least common input length.
A cell is (position,(width,(input word,output word))). A word is a set of
one-bit positions. No external natural numbers index a table. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic
variable {V : ZFCModel.{0}}


variable {s t i k x y u v w c o l : V.obj}

def tag (V : ZFCModel.{0}) (i k u v : V.obj) :=
  V.ordered i (V.ordered k (V.ordered u v))

def Row (V : ZFCModel.{0}) (s i k u v : V.obj) := V.mem (tag V i k u v) s

def MatchesWord (V : ZFCModel.{0}) (x u k : V.obj) :=
  ∀ n, V.mem n k → (V.mem n x ↔ V.mem n u)

def Term (V : ZFCModel.{0}) (o c s i k : V.obj) :=
  (∀ m, V.mem m o → ∀ a, V.mem a c → ∀ b, V.mem b c → Row V s i m a b →
    m = k ∧ V.sub a k ∧ V.sub b i) ∧
  (∀ a, V.mem a c → V.sub a k → ∃ b, V.mem b c ∧ Row V s i k a b ∧
    ∀ d, V.mem d c → Row V s i k a d → d = b) ∧
  ∀ j, V.mem j k → ∃ a, V.mem a c ∧ ∃ b, V.mem b c ∧ ∃ d, V.mem d c ∧
    ∃ f, V.mem f c ∧ Row V s i k a b ∧ Row V s i k d f ∧ MatchesWord V a d j ∧ b ≠ f

def Stem (V : ZFCModel.{0}) (o c s : V.obj) :=
  ∃ l, V.mem l o ∧
    (∀ i, V.mem i l → ∃ k, V.mem k o ∧ Term V o c s i k) ∧
    ∀ i, V.mem i o → ∀ k, V.mem k o → ∀ a, V.mem a c → ∀ b, V.mem b c →
      Row V s i k a b → V.mem i l

def Out (V : ZFCModel.{0}) (o c s i x v : V.obj) :=
  V.mem v c ∧ ∃ k, V.mem k o ∧ ∃ u, V.mem u c ∧
    Row V s i k u v ∧ MatchesWord V x u k

def Tags (V : ZFCModel.{0}) (o c T : V.obj) :=
  ∀ z, V.mem z T ↔ ∃ i k u v, V.mem i o ∧ V.mem k o ∧ V.mem u c ∧ V.mem v c ∧ z = tag V i k u v

theorem tags_exist (V : ZFCModel.{0}) :
    ∃ T, Tags V V.omega (C V) T := by
  obtain ⟨A,a⟩ := V.cartesian (C V) (C V)
  obtain ⟨B,b⟩ := V.cartesian V.omega A
  obtain ⟨T,t⟩ := V.cartesian V.omega B
  refine ⟨T,?_⟩
  intro z
  constructor
  · intro h
    obtain ⟨i,s,hi,hs,rfl⟩ := (t z).mp h
    obtain ⟨k,r,hk,hr,rfl⟩ := (b _).mp hs
    obtain ⟨u,v,hu,hv,rfl⟩ := (a _).mp hr
    exact ⟨i,k,u,v,hi,hk,hu,hv,rfl⟩
  · rintro ⟨i,k,u,v,hi,hk,hu,hv,rfl⟩
    exact (t _).mpr ⟨_,_,hi,(b _).mpr ⟨_,_,hk,(a _).mpr ⟨_,_,hu,hv,rfl⟩,rfl⟩,rfl⟩

theorem dRow (V : ZFCModel.{0}) (s i k u v : Nat) :
    V.D (fun a => Row V (a s) (a i) (a k) (a u) (a v)) := by
  have d : V.D (fun a => ∃ r t, r = V.ordered (a u) (a v) ∧ t = V.ordered (a k) r ∧
      V.atPair (a s) (a i) t) := by int16410
  apply d.congr
  intro a
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

macro "dyaFO" : tactic => `(tactic|
  repeat first | apply dRow | apply D.atom | apply D.equal | apply D.atPair | apply D.orderedEq
               | apply D.sub | apply D.both | apply D.either | apply D.iff | apply D.neg
               | apply D.imp | apply D.some | apply D.every)

theorem dTerm (V : ZFCModel.{0}) (o c s i k : Nat) :
    V.D (fun a => Term V (a o) (a c) (a s) (a i) (a k)) := by
  unfold Term MatchesWord
  dyaFO

theorem dStem (V : ZFCModel.{0}) (o c s : Nat) :
    V.D (fun a => Stem V (a o) (a c) (a s)) := by
  unfold Stem
  repeat first | apply dTerm | apply dRow | apply D.atom | apply D.both | apply D.some
               | apply D.every | apply D.imp

theorem dOut (V : ZFCModel.{0}) (o c s i x v : Nat) :
    V.D (fun a => Out V (a o) (a c) (a s) (a i) (a x) (a v)) := by
  unfold Out MatchesWord
  dyaFO

theorem bits_eq (a : V.sub u k) (b : V.sub v k) (m : MatchesWord V u v k) : u = v :=
  V.laws.ext _ _ fun i => ⟨fun e => (m i (a i e)).mp e,fun e => (m i (b i e)).mpr e⟩

theorem restrict_real (V : ZFCModel.{0}) (x k : V.obj) (hk : V.mem k V.omega) :
    ∃ u, V.mem u (C V) ∧ V.sub u k ∧ MatchesWord V x u k := by
  obtain ⟨a,h,t⟩ := trace V x k
  have sub := (V.laws.power_spec _ _).mp h
  exact ⟨a,(V.laws.power_spec _ _).mpr (fun _ m => V.omega_ord.1 _ hk _ (sub _ m)),sub,
    fun n e => ⟨fun z => (t n).mpr ⟨e,z⟩,fun z => ((t _).mp z).2⟩⟩

theorem term_total (h : Term V V.omega (C V) s i k) (hk : V.mem k V.omega)
    (x : V.obj) :
    ∃ v, Out V V.omega (C V) s i x v ∧ V.sub v i ∧
      ∀ y, Out V V.omega (C V) s i x y → y = v := by
  obtain ⟨a,ha,b,m⟩ := restrict_real V x k hk
  obtain ⟨v,hv,r,uniq⟩ := h.2.1 _ ha b
  refine ⟨v,⟨hv,k,hk,a,ha,r,m⟩,(h.1 _ hk _ ha _ hv r).2.2,?_⟩
  rintro y ⟨hy,j,hj,d,hd,t,n⟩
  obtain ⟨rfl,g,_⟩ := h.1 _ hj _ hd _ hy t
  have eq := bits_eq b g (fun l hl => (m l hl).symm.trans (n l hl))
  subst d
  exact uniq _ hy t

theorem term_local (h : Term V V.omega (C V) s i k)
    (t : Out V V.omega (C V) s i x v) (m : MatchesWord V x y k) :
    Out V V.omega (C V) s i y v := by
  obtain ⟨hv,j,hj,a,ha,r,e⟩ := t
  obtain ⟨rfl,_⟩ := h.1 _ hj _ ha _ hv r
  exact ⟨hv,_,hj,a,ha,r,fun n b => (m n b).symm.trans (e n b)⟩

theorem term_min (h : Term V V.omega (C V) s i k)
    (hk : V.mem k V.omega) {j : V.obj} (hj : V.mem j k) :
    ∃ a b d f, V.mem a (C V) ∧ V.mem d (C V) ∧ MatchesWord V a d j ∧
      Out V V.omega (C V) s i a b ∧ Out V V.omega (C V) s i d f ∧ b ≠ f := by
  obtain ⟨a,ha,b,hb,d,hd,f,hf,p,q,e,t⟩ := h.2.2 _ hj
  exact ⟨a,b,d,f,ha,hd,e,⟨hb,_,hk,_,ha,p,fun _ _ => Iff.rfl⟩,
    ⟨hf,_,hk,_,hd,q,fun _ _ => Iff.rfl⟩,t⟩

end IU13B2.Dyadic
