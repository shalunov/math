import DenseGuest1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

theorem common {U V x : M.obj} (a : GroupTopology G t) (hu : M.mem U t)
    (hv : M.mem V t) (xu : M.mem x U) (xv : M.mem x V) :
    ∃ W, M.mem W t ∧ M.mem x W ∧ M.sub W U ∧ M.sub W V := by
  obtain ⟨W,h⟩ := meet M U V
  exact ⟨W,a.inter U V W hu hv h,(h x).mpr ⟨xu,xv⟩,
    fun z hz => ((h z).mp hz).1,fun z hz => ((h z).mp hz).2⟩

theorem shrink {U : M.obj} (a : GroupTopology G t) (u : Neighborhood G t U) :
    ∃ W, Neighborhood G t W ∧ M.sub W U ∧ CubeInto G W U := by
  have ee : G.prod G.id G.id = G.id := (G.unit_law _ G.unit_mem).1
  have split (V) (v : Neighborhood G t V) : ∃ A, Neighborhood G t A ∧ M.sub A V ∧
      ∀ x y, M.mem x A → M.mem y A → M.mem (G.prod x y) V := by
    obtain ⟨B,C,hb,hc,eb,ec,p⟩ := a.mul _ _ G.unit_mem G.unit_mem _ v.1 (ee.symm ▸ v.2)
    obtain ⟨A,ha,ea,ab,ac⟩ := common G a hb hc eb ec
    exact ⟨A,⟨ha,ea⟩,fun x hx =>
      (show G.prod x G.id = x from (G.unit_law x (a.subsets _ ha _ hx)).2) ▸
        p x G.id (ab _ hx) ec,fun x y hx hy => p _ _ (ab _ hx) (ac _ hy)⟩
  obtain ⟨A,ha,b,p⟩ := split U u
  obtain ⟨W,hw,c,q⟩ := split A ha
  exact ⟨W,hw,fun x hx => b _ (c _ hx),fun x y z hx hy hz =>
    p _ _ (q _ _ hx hy) (c _ hz)⟩

def Mult (M : ZFCModel.{0}) (f x y z : M.obj) : Prop :=
  ∃ p, p = M.ordered x y ∧ M.atPair f p z

theorem mult_iff {x y z : M.obj} (hx : M.mem x G.carrier) (hy : M.mem y G.carrier) :
    Mult M G.mul x y z ↔ G.prod x y = z := by
  obtain ⟨_,p,m⟩ := G.binary
  constructor
  · rintro ⟨_,rfl,h⟩
    exact map_at m h
  · rintro rfl
    exact ⟨_,rfl,(m.2 _ ((p _).mpr ⟨x,y,hx,hy,rfl⟩)).2⟩

/-- A single step simultaneously shrinks the old set and accounts for
    the next section, even when that section is unusable. -/
def Advance (M : ZFCModel.{0}) (N R m i U V : M.obj) : Prop :=
  M.sub V U ∧ (∀ B, M.mem B N → (∀ z, M.mem z B ↔ M.atPair R z i) → M.sub V B) ∧
  ∀ x y z w r, M.mem x V → M.mem y V → M.mem z V → Mult M m x y w →
    Mult M m w z r → M.mem r U

theorem advance_iff {N R U V i : M.obj} (h : M.sub V G.carrier) :
    Advance M N R G.mul i U V ↔ M.sub V U ∧
      (∀ B, M.mem B N → (∀ z, M.mem z B ↔ M.atPair R z i) → M.sub V B) ∧
      CubeInto G V U := by
  refine and_congr_right' (and_congr_right' ⟨?_,?_⟩)
  · intro p x y z hx hy hz
    exact p x y z _ _ hx hy hz ((mult_iff G (h _ hx) (h _ hy)).mpr rfl)
      ((mult_iff G (product_mem G (h _ hx) (h _ hy)) (h _ hz)).mpr rfl)
  · intro p x y z w r hx hy hz hw hr
    obtain rfl := (mult_iff G (h _ hx) (h _ hy)).mp hw
    obtain rfl := (mult_iff G (product_mem G (h _ hx) (h _ hy)) (h _ hz)).mp hr
    exact p _ _ _ hx hy hz

variable {P N : M.obj}

theorem step_function (a : GroupTopology G t)
    (n : ∀ U, M.mem U N ↔ Neighborhood G t U) (p : M.Product M.omega N P) (R : M.obj) :
    ∃ f, M.Map f P P ∧ ∀ i U, M.mem i M.omega → M.mem U N →
      ∃ V, M.mem V N ∧ M.app f (M.ordered i U) = M.ordered (M.succ i) V ∧
        Advance M N R G.mul i U V := by
  have advance (i U) (hu : M.mem U N) : ∃ V, M.mem V N ∧ Advance M N R G.mul i U V := by
    obtain ⟨W,hw,sub,c⟩ := shrink G a ((n _).mp hu)
    by_cases ok : ∃ B, M.mem B N ∧ ∀ z, M.mem z B ↔ M.atPair R z i
    · obtain ⟨B,hb,sec⟩ := ok
      have b := (n _).mp hb
      obtain ⟨V,hv,ev,vw,vb⟩ := common G a hw.1 b.1 hw.2 b.2
      refine ⟨V,(n _).mpr ⟨hv,ev⟩,(advance_iff G (a.subsets _ hv)).mpr
        ⟨fun x hx => sub _ (vw _ hx),?_,fun x y z hx hy hz =>
          c x y z (vw _ hx) (vw _ hy) (vw _ hz)⟩⟩
      exact fun A _ s x hx => (s x).mpr ((sec x).mp (vb x hx))
    · exact ⟨W,(n _).mpr hw,(advance_iff G (a.subsets _ hw.1)).mpr
        ⟨sub,fun A ha s => (ok ⟨A,ha,s⟩).elim,c⟩⟩
  obtain ⟨T,ht⟩ := M.relate P P (push N (push R (M.env G.mul)))
    (fun s => ∃ i U j V, s 0 = M.ordered i U ∧ s 1 = M.ordered j V ∧ j = M.succ i ∧
      Advance M (s 2) (s 3) (s 4) i U V) (by unfold Advance Mult; sets16410)
  change M.Rel P P T (fun x y => ∃ i U j V, x = M.ordered i U ∧ y = M.ordered j V ∧
    j = M.succ i ∧ Advance M N R G.mul i U V) at ht
  obtain ⟨f,hf,c⟩ := ZFCModel.select ht (fun x hx => by
    obtain ⟨i,U,hi,hu,rfl⟩ := (p _).mp hx
    obtain ⟨V,hv,b⟩ := advance i U hu
    exact ⟨_,(p _).mpr ⟨_,V,M.laws.infinity.1.2 _ hi,hv,rfl⟩,i,U,_,V,rfl,rfl,rfl,b⟩)
  refine ⟨f,hf,fun i U hi hu => ?_⟩
  have h := (p _).mpr ⟨i,U,hi,hu,rfl⟩
  obtain ⟨j,W,_,V,e,q,rfl,b⟩ := c _ h
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨_,_,_,hv,eq⟩ := (p _).mp (hf.2 _ h).1
  exact ⟨V,(ordered_inj (eq.symm.trans q)).2 ▸ hv,q,b⟩

end IU1796.Ground
