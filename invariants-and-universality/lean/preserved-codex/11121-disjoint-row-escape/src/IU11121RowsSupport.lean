import IU11121RowsOrder
import IU11121RecursiveFinite
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

theorem list_prefix (V : ZFCModel.{0}) :
    ∃ L, Recursive.Fresh.Prefixes V L ∧ Recursive.Lists V L := by
  obtain ⟨L,ls,sm⟩ := Recursive.lists V
  refine ⟨L,⟨sm,fun _ h => ((ls _).mp h).1,?_⟩,ls⟩
  intro n hn u su
  exact (ls _).mpr ⟨fun z h => V.omega_ord.1 _ hn _ (su _ h),fin_sub (finite_num V hn) su⟩

def Row (V : ZFCModel.{0}) (j a t : V.obj) :=
  ∀ o, V.mem o t ↔ V.mem o j ∧ ∃ n, o = V.ordered a n

theorem row (V : ZFCModel.{0}) (j a : V.obj) : ∃ t, Row V j a t :=
  V.cut j (V.env a) (fun e => ∃ n, e 0 = V.ordered (e 1) n) (by sets16410)

theorem row_outside (outside : ¬ V.mem a l) (rt : Row V R.bits a t) :
    Disjoint V.toSets R'.bits t := by
  intro z m h
  obtain ⟨_,i,eq⟩ := (rt _).mp h
  subst z
  exact outside ((prod_mem R'.product.1).mp m).1

theorem row_escape (big : ¬ FiniteSet V J) (sub : V.sub J k)
    (fs : FiniteSubset V.toSets s R.bits) :
    ∃ a, V.mem a J ∧ ∀ t, Row V R.bits a t → Disjoint V.toSets s t := by
  obtain ⟨T,hT⟩ := V.relate V.omega V.omega (V.env V.omega)
    (fun z => z 1 = z 0) (by sets16410)
  obtain ⟨f,mf,hf⟩ := select hT (fun i hi => ⟨i,hi,rfl⟩)
  change ∀ i, V.mem i V.omega → V.app f i = i at hf
  obtain ⟨H,bu,col⟩ := columns R.product.1 sub mf
    (fun i j hi hj eq => (hf i hi).symm.trans (eq.trans (hf j hj)))
  obtain ⟨a,ha,avoid⟩ := bu.free big fs
  refine ⟨a,ha,fun t rt z hz m => ?_⟩
  obtain ⟨bj,i,eq⟩ := (rt _).mp m
  subst z
  have hi := ((prod_mem R.product.1).mp bj).2
  exact avoid i hi (by rw [col a ha i hi,hf _ hi]; exact hz)

theorem bank_input (codes : CodeSupport R') (sq : ProdSet V.toSets V.omega V.omega Y)
    {T' : W'.obj} (sub : W'.sub T' (R'.old Y)) :
    ∃ q f, V.Map q V.omega Y ∧ V.Onto q V.omega Y ∧ V.Map f V.omega R'.events ∧
      ∀ n, V.mem n V.omega →
      (W'.mem (R'.old (V.app q n)) T' ↔ W'.mem (R'.old (V.app f n)) R'.G) := by
  have h0 := V.laws.infinity.1.1
  obtain ⟨_,_,_,_,q,f,mq,oq,mf,read⟩ := codes Y (V.omega_square sq)
    ⟨_,(prod_mem sq).mpr ⟨h0,h0⟩⟩ T' sub
  exact ⟨q,f,mq,oq,mf,fun i hi => (read i hi).2⟩

end
end IU11121.Spectra.FreshRows
