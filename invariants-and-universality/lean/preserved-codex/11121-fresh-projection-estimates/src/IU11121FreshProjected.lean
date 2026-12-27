import IU11121FreshBank
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} {R : RandomOver V W k}
variable {W' : ZFCModel.{0}} {S' : RandomOver V W' l} {T' : W'.obj}

def Relative (V : ZFCModel.{0}) (x p B c : V.obj) : Prop :=
  ∀ z y, V.mem z x → V.mem y x → V.app p z = V.app p y →
    (V.mem z B ↔ V.mem y B) → (V.mem z c ↔ V.mem y c)

def IndependentOrder (V : ZFCModel.{0}) (x b μ p B Z : V.obj) : Prop :=
  ∀ c, V.mem c b → Relative V x p B c → ∀ d e, V.mem d Z → V.mem e Z →
    V.sub (V.app μ d) (V.app μ e) → Compare V μ c d e

theorem localize (proj : ∀ i, V.mem i V.omega → OnProjection V x p (V.app U i))
    (mU : V.Map U V.omega b) (hr : V.mem r Z)
    (closed : ∀ u d, V.mem u L → Cup V u A d → V.mem d Z)
    (indep : IndependentOrder V x b μ p B Z) :
    LocalBound V x b μ U A B L (V.app μ r) r := by
  intro c u d hc _ stable hu cu le
  apply indep c hc _ d r (closed u d hu cu) hr le
  intro z y hz hy eq bb
  refine stable _ _ hz hy bb ?_
  intro i a ia
  rw [← map_at mU ia]
  exact proj i (pair_domain mU ia).1 _ _ hz hy eq

theorem bounded_iff {H P : V.obj → Prop} (pr : Probability V.toSets x b μ)
    (pref : Prefixes V L) (mA : V.Map A V.omega b)
    (eq : ∀ i, V.mem i V.omega → (H (V.app U i) ↔ P i)) :
    Bounded V L μ U A q H ↔
      ∀ u, V.mem u L → (∀ i, V.mem i u → P i) → ∀ d, Cup V u A d → V.sub (V.app μ d) q := by
  obtain ⟨_,mg⟩ := pr.2.1
  constructor
  · intro h u hu hp d cd
    have sub := pref.inside u hu
    obtain ⟨v,hv,cv⟩ := slice_cup pr.1 (sub_bound sub) mA sub
    have hd : V.mem d b := (V.laws.ext v d (fun z => (cv z).trans (cd z).symm)) ▸ hv
    exact h u hu (fun i hi => (eq i (sub i hi)).mpr (hp i hi)) d _ cd (mg.2 _ hd).2
  intro h u hu hp d a cd pa
  rw [← map_at mg pa]
  exact h u hu (fun i hi => (eq i (pref.inside u hu i hi)).mp (hp i hi)) d cd

theorem projection_avoid
    (mono : Mono V R.events R.ν) (plus : Plus V) (pref : Prefixes V L)
    (sq : ProdSet V.toSets V.omega V.omega Y)
    (meas : Meas V.toSets R.space R.events S'.space S'.events p)
    (link : ∀ a t, V.mem a S'.events → Pre V.toSets R.space p a t →
      (W.mem (R.old t) R.G ↔ W'.mem (S'.old a) S'.G))
    (mq : V.Map q V.omega Y) (oq : V.Onto q V.omega Y) (mf : V.Map f V.omega S'.events)
    (ev : ∀ n, V.mem n V.omega →
      (W'.mem (S'.old (V.app q n)) T' ↔ W'.mem (S'.old (V.app f n)) S'.G))
    (mA : V.Map A V.omega X) (mr : V.Map r V.omega R.events)
    (hA : ∀ j, V.mem j V.omega → V.Map (V.app A j) V.omega R.events)
    (small : ∀ a, ∃ j, V.mem j V.omega ∧ ¬ V.mem a (V.app R.ν (V.app r j)))
    (hr : ∀ j, V.mem j V.omega → V.mem (V.app r j) Z)
    (closed : ∀ j u d, V.mem j V.omega → V.mem u L → Cup V u (V.app A j) d → V.mem d Z)
    (indep : IndependentOrder V R.space R.events R.ν p R.space Z)
    (safe : ∀ j u, V.mem j V.omega → V.mem u L →
      (∀ i, V.mem i u → W'.mem (S'.old (V.ordered j i)) T') →
      ∀ d, Cup V u (V.app A j) d → V.sub (V.app R.ν d) (V.app R.ν (V.app r j))) :
    ∃ j, V.mem j V.omega ∧ ∀ i, V.mem i V.omega →
      W'.mem (S'.old (V.ordered j i)) T' →
      ¬ W.mem (R.old (V.app (V.app A j) i)) R.G := by
  obtain ⟨_,U,mU,read⟩ := bank sq meas link mq oq mf ev
  have pr := R.product.2.2.2.1
  obtain ⟨j,hj,no⟩ := avoid pr mono plus pref (reader R mono) (fun _ h => (positive h).2)
    mU mA mr (fun i hi => (read i hi).1) hA small
    (fun j hj => localize (fun i hi => ((read j hj).2 i hi).1) (read j hj).1 (hr _ hj)
      (fun u d => closed j u d hj) indep)
    (fun j hj => (bounded_iff pr pref (hA _ hj)
      (H := fun a => W.mem (R.old a) R.G)
      (P := fun i => W'.mem (S'.old (V.ordered j i)) T')
      (fun i hi => ((read j hj).2 i hi).2)).mpr (fun u => safe j u hj))
  exact ⟨j,hj,fun i hi m h => no ⟨i,hi,(((read j hj).2 i hi).2).mpr m,h⟩⟩

theorem projection_block
    (mono : Mono V R.events R.ν) (plus : Plus V) (pref : Prefixes V L)
    (sq : ProdSet V.toSets V.omega V.omega Y)
    (meas : Meas V.toSets R.space R.events S'.space S'.events p)
    (link : ∀ a t, V.mem a S'.events → Pre V.toSets R.space p a t →
      (W.mem (R.old t) R.G ↔ W'.mem (S'.old a) S'.G))
    (mq : V.Map q V.omega Y) (oq : V.Onto q V.omega Y) (mf : V.Map f V.omega S'.events)
    (ev : ∀ n, V.mem n V.omega →
      (W'.mem (S'.old (V.app q n)) T' ↔ W'.mem (S'.old (V.app f n)) S'.G))
    (mA : V.Map A J X) (mr : V.Map r J R.events)
    (hA : ∀ j, V.mem j J → V.Map (V.app A j) V.omega R.events)
    (drop : ∀ d, Positive V.toSets R.events R.ν d → ∃ j B Z,
      V.mem j J ∧ V.mem B R.events ∧ V.mem (V.app r j) Z ∧
      (∀ u a, V.mem u L → Cup V u (V.app A j) a → V.mem a Z) ∧
      ¬ Compare V R.ν B d (V.app r j) ∧ IndependentOrder V R.space R.events R.ν p B Z)
    (safe : ∀ j u, V.mem j J → V.mem u L →
      (∀ i, V.mem i u → W'.mem (S'.old (V.ordered V.empty i)) T') →
      ∀ d, Cup V u (V.app A j) d → V.sub (V.app R.ν d) (V.app R.ν (V.app r j))) :
    ∃ j, V.mem j J ∧ ∀ i, V.mem i V.omega →
      W'.mem (S'.old (V.ordered V.empty i)) T' →
      ¬ W.mem (R.old (V.app (V.app A j) i)) R.G := by
  obtain ⟨F,u,mu,read⟩ := bank sq meas link mq oq mf ev
  have h0 := V.laws.infinity.1.1
  obtain ⟨t,ht⟩ := V.relate J F (V.env (V.app u V.empty)) (fun z => z 1 = z 2) (by sets16410)
  obtain ⟨U,mU,eq⟩ := select ht (fun _ _ => ⟨_,(mu.2 _ h0).1,rfl⟩)
  change ∀ j, V.mem j J → V.app U j = V.app u V.empty at eq
  have hU (j) (hj : V.mem j J) : V.Map (V.app U j) V.omega R.events :=
    (eq j hj).symm ▸ (read _ h0).1
  have pr := R.product.2.2.2.1
  obtain ⟨j,hj,no⟩ := block (R := R) mono plus pref (reader R mono) mU mA mr hU hA (by
    intro d hd
    obtain ⟨j,B,Z,hj,hb,hr,closed,ng,indep⟩ := drop d hd
    refine ⟨j,B,hj,hb,ng,?_⟩
    rw [eq j hj]
    exact localize (fun i hi => ((read _ h0).2 i hi).1) (read _ h0).1 hr closed indep) (by
    intro j hj
    rw [eq j hj]
    exact (bounded_iff pr pref (hA _ hj)
      (H := fun a => W.mem (R.old a) R.G)
      (P := fun i => W'.mem (S'.old (V.ordered V.empty i)) T')
      (fun i hi => ((read _ h0).2 i hi).2)).mpr (fun z => safe j z hj))
  rw [eq j hj] at no
  exact ⟨j,hj,fun i hi m h => no ⟨i,hi,(((read _ h0).2 i hi).2).mpr m,h⟩⟩

end
end IU11121.Spectra.Recursive.Fresh
