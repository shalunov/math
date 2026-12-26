import InternalCentralKill16410
import CountableFamilies16410

/-! The exact omega-bit row expansion of the omitted-bipartite-graph
argument at the fixed singular continuum. Every row label is an
actual internal omega-sequence of the original host, and the decoder
is chosen before the given table. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

namespace IU16410.CentralPool
open ZFCModel
variable {M : ZFCModel.{0}}

def BinaryUniversal (P R I J : M.obj) : Prop :=
  ∀ E, ∃ f g, M.Map f I P ∧ M.Map g J P ∧
    ∀ i j, M.mem i I → M.mem j J →
      (M.atPair E i j ↔ M.atPair R (M.app f i) (M.app g j))

def TableDecoder (M : ZFCModel.{0}) (I J IJ K L P LP F : M.obj) : Prop :=
  M.Map F LP K ∧ ∀ T, M.Map T IJ K → ∃ f g, M.Map f I L ∧ M.Map g J P ∧
    ∀ i j, M.mem i I → M.mem j J →
      M.app F (M.ordered (M.app f i) (M.app g j)) = M.app T (M.ordered i j)

private def BitsRead (M : ZFCModel.{0}) (R f p w a : M.obj) : Prop :=
  ∀ n, M.mem n w → (M.mem n a ↔ ∃ y, M.atPair f n y ∧ M.atPair R y p)

private theorem dBitsRead (M : ZFCModel.{0}) (R f p w a : Nat) :
    M.D (fun s => BitsRead M (s R) (s f) (s p) (s w) (s a)) := by
  unfold BitsRead
  sets16410

private theorem decoder_exists {K P R L LP h : M.obj} (_lb : ∀ f, M.mem f L ↔ M.Map f M.omega P)
    (hLP : M.Product L P LP) (map : M.Map h (M.power M.omega) K) :
    ∃ F, M.Map F LP K ∧ ∀ f p, M.mem f L → M.mem p P →
      ∃ a, M.mem a (M.power M.omega) ∧ BitsRead M R f p M.omega a ∧
        M.atPair h a (M.app F (M.ordered f p)) := by
  let pars := push R (push M.omega (push (M.power M.omega) (M.env h)))
  obtain ⟨r,hr⟩ := M.relate LP K pars
    (fun s => ∃ f p a, s 0 = M.ordered f p ∧ M.mem a (s 4) ∧ BitsRead M (s 2) f p (s 3) a ∧
      M.atPair (s 5) a (s 1))
    (by
      apply D.some
      apply D.some
      apply D.some
      exact (D.orderedEq M 3 2 1).both ((D.atom M 0 10).both
        ((dBitsRead M 8 2 1 9 0).both (D.atPair M 11 0 4))))
  change M.Rel LP K r (fun z y => ∃ f p a, z = M.ordered f p ∧ M.mem a (M.power M.omega) ∧
    BitsRead M R f p M.omega a ∧ M.atPair h a y) at hr
  obtain ⟨F,Fm,Fread⟩ := select hr (fun z hz => by
    obtain ⟨f,p,hf,hp,rfl⟩ := (hLP z).mp hz
    obtain ⟨A,hA⟩ := M.cut M.omega (push f (push R (M.env p)))
      (fun s => ∃ y, M.atPair (s 1) (s 0) y ∧ M.atPair (s 2) y (s 3)) (by sets16410)
    have aw : M.mem A (M.power M.omega) :=
      (M.laws.power_spec _ _).mpr (fun x hx => ((hA _).mp hx).1)
    exact ⟨_,(map.2 _ aw).1,f,p,A,rfl,aw,fun n hn =>
      (hA n).trans (and_iff_right hn),(map.2 _ aw).2⟩)
  refine ⟨F,Fm,fun f p hf hp => ?_⟩
  obtain ⟨u,v,a,eq,aw,ar,ah⟩ := Fread _ ((hLP _).mpr ⟨f,p,hf,hp,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj eq
  exact ⟨a,aw,ar,ah⟩

private def DecodeAxis (M : ZFCModel.{0}) (f i w u : M.obj) : Prop :=
  ∀ n, M.mem n w → ∃ x z, x = M.ordered i n ∧ M.atPair f x z ∧ M.atPair u n z

private theorem dDecodeAxis (M : ZFCModel.{0}) (f i w u : Nat) :
    M.D (fun s => DecodeAxis M (s f) (s i) (s w) (s u)) := by unfold DecodeAxis; sets16410

private theorem bundle_rows {I W P L f : M.obj} (rowSpace : M.Product I M.omega W)
    (bank : ∀ f, M.mem f L ↔ M.Map f M.omega P) (fm : M.Map f W P) :
    ∃ rows, M.Map rows I L ∧ ∀ i, M.mem i I → ∀ n, M.mem n M.omega →
      M.app (M.app rows i) n = M.app f (M.ordered i n) := by
  obtain ⟨r,hr⟩ := M.relate I L (push f (M.env M.omega))
    (fun s => DecodeAxis M (s 2) (s 0) (s 3) (s 1)) (dDecodeAxis M 5 0 6 1)
  change M.Rel I L r (fun i u => DecodeAxis M f i M.omega u) at hr
  obtain ⟨g,gm,gread⟩ := select hr (fun i hi => by
    obtain ⟨r,hr⟩ := M.relate M.omega P (push f (M.env i))
      (fun s => ∃ p, p = M.ordered (s 3) (s 0) ∧ M.atPair (s 2) p (s 1)) (by sets16410)
    change M.Rel M.omega P r (fun n y => ∃ p, p = M.ordered i n ∧ M.atPair f p y) at hr
    have h (n) (hn : M.mem n M.omega) : M.mem (M.ordered i n) W :=
      (rowSpace _).mpr ⟨i,n,hi,hn,rfl⟩
    obtain ⟨rm,rr⟩ := Rel.map hr (fun n hn => by
      refine ⟨_,(fm.2 _ (h n hn)).1,⟨_,rfl,(fm.2 _ (h n hn)).2⟩,?_⟩
      rintro y _ ⟨_,rfl,fy⟩
      exact (map_at fm fy).symm)
    exact ⟨r,(bank r).mpr rm,fun n hn => by
      obtain ⟨x,rfl,edge⟩ := rr n hn
      exact ⟨_,_,rfl,edge,(rm.2 n hn).2⟩⟩)
  refine ⟨g,gm,fun i hi n hn => ?_⟩
  obtain ⟨x,z,rfl,fx,rz⟩ := gread i hi n hn
  exact (map_at ((bank _).mp (gm.2 i hi).1) rz).trans (map_at fm fx).symm

private def ExpandedBit (M : ZFCModel.{0}) (T code u j : M.obj) : Prop :=
  ∃ i n p v s, u = M.ordered i n ∧ p = M.ordered i j ∧
    M.atPair T p v ∧ M.atPair code v s ∧ M.mem n s

private theorem dExpandedBit (M : ZFCModel.{0}) (T code u j : Nat) :
    M.D (fun s => ExpandedBit M (s T) (s code) (s u) (s j)) := by
  unfold ExpandedBit
  sets16410

/-- The real-to-color lifting at the exact fixed δ=ω, cardinal
K=2^ω. A single decoder on the same two label banks works for every
internal table, if a single binary relation works on all bit expansions. -/
theorem binary_universal_yields_tables {K P R I J IJ W : M.obj}
    (hc : M.Equinum (M.power M.omega) K) (small : M.AtMost P K)
    (ij : M.Product I J IJ) (iw : M.Product I M.omega W)
    (binary : BinaryUniversal (M := M) P R W J) :
    ∃ L LP F, M.AtMost L K ∧ M.Product L P LP ∧ TableDecoder M I J IJ K L P LP F := by
  obtain ⟨L,lb⟩ := M.map_space M.omega P
  obtain ⟨LP,hLP⟩ := M.cartesian L P
  obtain ⟨h,hmap,hinj,honto⟩ := hc
  obtain ⟨code,cmap,_,_,inverseCode⟩ := inverse hmap hinj honto
  obtain ⟨F,Fm,read⟩ := decoder_exists lb hLP hmap
  refine ⟨L,LP,F,sequence_mono (continuum_power M ⟨h,hmap,hinj,honto⟩) small
    (fun f hf => (lb f).mp hf),hLP,Fm,?_⟩
  intro T Tm
  obtain ⟨E,hE⟩ := M.relate W J (push T (M.env code))
    (fun s => ExpandedBit M (s 2) (s 3) (s 0) (s 1)) (dExpandedBit M 5 6 0 1)
  change M.Rel W J E (ExpandedBit M T code) at hE
  obtain ⟨f,g,fm,gm,univ⟩ := binary E
  obtain ⟨rows,rowsM,rowsRead⟩ := bundle_rows iw lb fm
  refine ⟨rows,g,rowsM,gm,fun i j hi hj => ?_⟩
  have codeDom := (ij (M.ordered i j)).mpr ⟨i,j,hi,hj,rfl⟩
  have colorK := (Tm.2 _ codeDom).1
  obtain ⟨B,Bω,Br,Bh⟩ := read _ _ (rowsM.2 i hi).1 (gm.2 j hj).1
  have eq : B = M.app code (M.app T (M.ordered i j)) := by
    apply M.laws.ext
    intro n
    by_cases hn : M.mem n M.omega
    · have inW := (iw (M.ordered i n)).mpr ⟨i,n,hi,hn,rfl⟩
      have hbit : ExpandedBit M T code (M.ordered i n) j ↔
          M.mem n (M.app code (M.app T (M.ordered i j))) := by
        constructor
        · rintro ⟨a,b,p,v,s,eq,rfl,t,c,nb⟩
          obtain ⟨rfl,rfl⟩ := ordered_inj eq
          have ev := map_at Tm t
          subst v
          exact (map_at cmap c).symm ▸ nb
        · intro bit
          exact ⟨i,n,_,_,_,rfl,rfl,(Tm.2 _ codeDom).2,(cmap.2 _ colorK).2,bit⟩
      have out : (∃ y, M.atPair (M.app rows i) n y ∧ M.atPair R y (M.app g j)) ↔
          M.atPair R (M.app f (M.ordered i n)) (M.app g j) := by
        have row := (lb _).mp (rowsM.2 i hi).1
        refine ⟨?_,?_⟩
        · rintro ⟨y,ny,edge⟩
          exact (rowsRead i hi n hn) ▸ (map_at row ny).symm ▸ edge
        · intro edge
          exact ⟨_,(row.2 n hn).2,(rowsRead i hi n hn).symm ▸ edge⟩
      exact (Br n hn).trans (out.trans ((univ _ j inW hj).symm.trans ((hE.2 _ _ inW hj).trans hbit)))
    · exact ⟨fun p => (hn ((M.laws.power_spec _ _).mp Bω _ p)).elim,
        fun p => (hn ((M.laws.power_spec _ _).mp (cmap.2 _ colorK).1 _ p)).elim⟩
  have inverseMap : M.app h (M.app code (M.app T (M.ordered i j))) = M.app T (M.ordered i j) :=
    by
      obtain ⟨u,hu,e⟩ := honto _ colorK
      rw [← e,inverseCode u hu]
  exact (map_at hmap Bh).symm.trans ((congrArg (M.app h) eq).trans inverseMap)

end IU16410.CentralPool

#print axioms IU16410.CentralPool.binary_universal_yields_tables
