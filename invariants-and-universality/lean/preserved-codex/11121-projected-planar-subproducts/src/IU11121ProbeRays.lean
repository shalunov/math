import IU11121DiagramSigma
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def AxisValue (V : ZFCModel.{0}) (i p f : V.obj) (left : Bool) :=
  V.Map f p i ∧ ∀ x y, V.mem x i → V.mem y i →
    V.app f (V.ordered x y) = if left then x else y

theorem second_map (pr : ProdSet V.toSets i i p) :
    ∃ f, AxisValue V i p f false := by
  obtain ⟨T,hT⟩ := V.relate p i (V.env p)
    (fun z => ∃ x, z 0 = V.ordered x (z 1)) (by sets16410)
  obtain ⟨f,mf,val⟩ := select hT (by
    intro z hz
    obtain ⟨x,y,_,hy,e⟩ := (pr _).mp hz
    exact ⟨y,hy,x,e⟩)
  refine ⟨f,mf,?_⟩
  intro x y hx hy
  obtain ⟨_,eq⟩ := val _ ((pr _).mpr ⟨_,_,hx,hy,rfl⟩)
  exact (ordered_inj (M := V) eq).2.symm

theorem DiagramSet.bit {left : Bool} (db : DiagramSet V i p Q L b) (pool : Pool V p L)
    (pr : ProdSet V.toSets i i p) (av : AxisValue V i p f left) (hq : V.mem q Q) :
    ∃ a, V.mem a b ∧ ∀ z, V.mem z a ↔ V.mem z p ∧ V.mem q (V.app f z) := by
  obtain ⟨a,ha⟩ := V.cut p (push f (V.env q))
    (fun s => ∃ y, V.atPair (s 1) (s 0) y ∧ V.mem (s 2) y) (by sets16410)
  have eq (z) : V.mem z a ↔ V.mem z p ∧ V.mem q (V.app f z) := by
    refine (ha _).trans (and_congr_right fun hz => ?_)
    exact ⟨fun ⟨y,fy,qy⟩ => (map_at av.1 fy).symm ▸ qy,fun m => ⟨_,(av.1.2 _ hz).2,m⟩⟩
  refine ⟨a,?_,eq⟩
  refine (db a).mpr ⟨fun _ h => ((eq _).mp h).1,V.singleton a,?_,countable_one V _,
    (Forcing.singleton_iff V.laws a a).mpr rfl,?_⟩
  · intro z hz
    rw [(Forcing.singleton_iff V.laws _ _).mp hz]
    exact pool.event (fun _ m => ((eq _).mp m).1)
  intro x y v hx hy hv
  have ap (x y) (hx : V.mem x i) (hy : V.mem y i) : V.mem (V.ordered x y) p :=
    (prod_mem pr).mpr ⟨hx,hy⟩
  have prob : Probe V i a q left := by
    intro x y hx hy
    unfold Sets.atPair
    rw [eq,av.2 _ _ hx hy,and_iff_right (ap _ _ hx hy)]
  rw [prob _ _ hx hy]
  cases left with
  | true => exact hv.2.1 _ _ ((Forcing.singleton_iff V.laws a a).mpr rfl) hq prob
  | false => exact hv.2.2.1 _ _ ((Forcing.singleton_iff V.laws a a).mpr rfl) hq prob

end
end IU11121.Spectra
