import FaceAddresses1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (U : Space M) {Y K F G D : ZFSet.{u}}

/- Coding sequences of ordinals by subsets of omega when the
continuum is K, using the ground injection of the countable grid. -/
def HasBit {M : ZFSet.{u}} (W Y F G f i : ZFSet.{u}) :=
  ∃ n ∈ W, ∃ m ∈ W, ∃ y ∈ Y, ∃ z ∈ M, pair n z ∈ f ∧ pair y z ∈ F ∧
    m ∈ y ∧ pair (pair n m) i ∈ G

variable {A : Type (u+1)} {e : Env M A} {w y f g s i : A → ZFSet.{u}}

def bitSyntax (hw : Slot e w) (hy : Slot e y) (hf : Slot e f) (hg : Slot e g)
    (hs : Slot e s) (hi : Slot e i) :
    Test e (fun v => HasBit (M := M) (w v) (y v) (f v) (g v) (s v) (i v)) :=
  Test.someIn U hw (Test.someIn U hw.up (Test.someIn U hy.up.up (Test.ex
    ((Test.edge U Slot.new.up.up.up Slot.new hs.up.up.up.up).and
      ((Test.edge U Slot.new.up Slot.new hf.up.up.up.up).and
        ((Test.mem Slot.new.up.up Slot.new.up).and
          (markTest U Slot.new.up.up.up Slot.new.up.up hi.up.up.up.up hg.up.up.up.up)))))))

include U in
theorem seq_bits (hw : omega ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (hg : G ∈ M)
    (hd : D ∈ M) :
    relation D Y (fun s y => ∀ i ∈ omega, i ∈ y ↔ HasBit (M := M) omega Y F G s i) ∈ M := by
  have w := (two hf hg).cons hw
  have v := (w.cons hy).cons hd
  exact relation_mem U hd hy w (Test.every U (parameter v 2).up.up
    ((Test.mem Slot.new Slot.new.up).iff (bitSyntax U (parameter v 2).up.up.up
      (parameter v 1).up.up.up (parameter v 3).up.up.up (parameter v 4).up.up.up
      Slot.new.up.up Slot.new)))

include U in
theorem bit_code (hw : omega ∈ M) (hy : Y ∈ M) (hf : F ∈ M) (hg : G ∈ M)
    {T} (ht : T ∈ M) :
    ZFSet.sep (HasBit (M := M) omega Y F G T) omega ∈ M := by
  have v := (((two hf hg).cons ht).cons hy).cons hw
  exact coded U hw v (bitSyntax U (parameter v 0) (parameter v 1)
    (parameter v 3) (parameter v 4) (parameter v 2) input)

theorem uncode (p : Injects Y K F) (k : Injects grid omega G)
    {s y n z i m} (d : IsFunc omega K s) (r : pair n z ∈ s)
    (u : pair y z ∈ F) (a : pair (pair n m) i ∈ G)
    (b : HasBit (M := M) omega Y F G s i) : m ∈ y := by
  obtain ⟨n',_,m',_,y',_,z',_,q,t,l,e⟩ := b
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (k.2 _ _ _ e a)
  rw [func_single d q r] at t
  exact p.2 _ _ _ t u ▸ l


include U in
theorem sequences_in_continuum (hw : omega ∈ M) (hk : K ∈ M) (ord : OrdinalSet K)
    (pw : PowerSize M omega K) (b : Below M grid omega) :
    ∃ D, Sequences M omega K D ∧ Below M D K := by
  obtain ⟨Y,hy,r,F,hf,p,onto⟩ := pw
  have y : Pow M omega Y := ⟨hy,fun t => ⟨fun e =>
    ⟨U.down hy e,(r _ (U.down hy e)).mp e⟩,fun e => (r _ e.1).mpr e.2⟩⟩
  obtain ⟨G,hg,k⟩ := b
  obtain ⟨D,d⟩ := U.sequences hw hk
  let R := fun s y : ZFSet.{u} => ∀ i ∈ omega, i ∈ y ↔ HasBit (M := M) omega Y F G s i
  have back {s t z n v w} (u : s ∈ D) (j : t ∈ D)
      (e : R s z) (l : R t z) (a : pair n v ∈ s) (b : pair n w ∈ t) : v = w := by
    have f := ((d.2 _).mp u).2
    have g := ((d.2 _).mp j).2
    obtain ⟨hn,vc⟩ := pair_mem_prod.mp (f.1 a)
    have wc := (pair_mem_prod.mp (g.1 b)).2
    obtain ⟨x,xc,xv⟩ := onto _ vc
    obtain ⟨x',xc',xw⟩ := onto _ wc
    have bits (m) (mc : m ∈ omega) : m ∈ x ↔ m ∈ x' := by
      obtain ⟨i,ij,_⟩ := k.1.2 _ (show pair n m ∈ grid from pair_mem_prod.mpr ⟨hn,mc⟩)
      have ic := (pair_mem_prod.mp (k.1.1 ij)).2
      exact ⟨fun h => uncode p k g b xw ij ((l _ ic).mp ((e _ ic).mpr
        ⟨_,hn,_,mc,_,xc,_,U.down hk vc,a,xv,h,ij⟩)),
        fun h => uncode p k f a xv ij ((e _ ic).mp ((l _ ic).mpr
        ⟨_,hn,_,mc,_,xc',_,U.down hk wc,b,xw,h,ij⟩))⟩
    have eq : x = x' := ZFSet.ext fun m =>
      ⟨fun h => (bits m (((y.2 _).mp xc).2 h)).mp h,fun h => (bits m (((y.2 _).mp xc').2 h)).mpr h⟩
    exact func_single p.1 (eq ▸ xv) xw
  refine ⟨D,d,least_index U d.1 hy hk ord ⟨F,hf,p⟩
    (seq_bits U hw hy hf hg d.1) ?_ ?_⟩
  · intro s u
    have m := bit_code U hw hy hf hg ((d.2 _).mp u).1
    have t := (y.2 _).mpr ⟨m,fun _ e => (mem_sep.mp e).1⟩
    exact ⟨_,t,rel_mem.mpr ⟨u,t,fun _ e => mem_sep.trans (and_iff_right e)⟩⟩
  intro s t z a b
  obtain ⟨u,_,es⟩ := rel_mem.mp a
  obtain ⟨j,_,et⟩ := rel_mem.mp b
  have f := ((d.2 _).mp u).2
  have g := ((d.2 _).mp j).2
  apply ZFSet.ext
  intro x
  constructor
  · intro h
    obtain ⟨n,i,v,_,rfl⟩ := mem_prod.mp (f.1 h)
    obtain ⟨w,q,_⟩ := g.2 _ i
    exact (back u j es et h q).symm ▸ q
  intro h
  obtain ⟨n,i,v,_,rfl⟩ := mem_prod.mp (g.1 h)
  obtain ⟨w,q,_⟩ := f.2 _ i
  exact back u j es et q h ▸ q

end IU1634.Internal
