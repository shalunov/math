import IU11121RowsJointAxes
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

/-- One Borel graph, from the generic itself, works simultaneously for
all full-outer-measure relations in the old model. -/
theorem single_graph [Countable V.obj] (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (P : Presentation (InternalTree.order V.toSets .star Φ N))
    (g₀ : Generic (InternalTree.order V.toSets .star Φ N) G₀)
    (sq : ProdSet V.toSets V.two V.omega K) (law : Data V K X b c g μ)
    (sy : Space V V.omega Y)
    (left : Axis V K X Y V.empty p) (right : Axis V K X Y V.one q)
    {Y' b' c' g' μ' : (extension P g₀).obj}
    (out : Data (extension P g₀) (extension P g₀).omega Y' b' c' g' μ') :
    ∃ a, Meas (extension P g₀).toSets Y' b' Y' b' a ∧ PortableGraph (extension P g₀) a ∧
      OldGraph V (extension P g₀) (check P g₀) X b μ p q b' μ' a := by
  let M := extension P g₀
  let ι := check P g₀
  have bc : BaseChange V M ι := ground_change P g₀
  have st : StandardApp M := normalized P g₀
  obtain ⟨d,C,bk⟩ := digit_book std sc
  obtain ⟨J,db⟩ := bit_domain std bk.1 (fun _ m => m)
  obtain ⟨L,jb⟩ := joint_bits std bk.1 (fun _ m => m)
  obtain ⟨f,mf,inj,of'⟩ := digit_count sc bk db
  obtain ⟨r,mr,ir,_,inv⟩ := inverse mf inj of'
  obtain ⟨h,mh,ih,oh,jo⟩ := joint_order std db jb sq mf inj of'
  obtain ⟨Z,B,D₀,U,ν,joint⟩ := Data.for_bits V L
  obtain ⟨t,ln⟩ := lens_of law.alg.1 joint.alg.1 mh ih
  obtain ⟨Z₁,b₁,c₁,g₁,ν₁,bits⟩ := Data.for_bits M (ι J)
  obtain ⟨v,view,ev⟩ := axis_reindex bc mf inj bits.alg.1 out.alg.1
  obtain ⟨F,mat,test⟩ := graph_borel_hit std sc P g₀ bk db jb joint bits
  have sc' := bc.scale sc
  have bk' := bc.book sc bk
  have db' := bc.domain bk.1 db
  have mr' : M.Map (ι r) (ι J) M.omega := bc.omega ▸ bc.map mr
  obtain ⟨a,ma,gr⟩ := matrix_graph st sc' bk' db' mat mr' (bc.injOn mr ir) out
  refine ⟨a,ma,portable_matrix st sc' bk' db' mat mr' (bc.injOn mr ir) gr,?_⟩
  intro H _ full A pos
  obtain ⟨H₀,ph,rd⟩ := full_reindex joint law ln oh full
  obtain ⟨K₀,kr⟩ := V.cut Z (V.env H₀) (fun z => V.mem (z 0) (z 1)) (by sets16410)
  have kp : MeetsPositive V B ν K₀ := by
    intro E pe
    obtain ⟨w,mw,k⟩ := ph _ pe
    exact ⟨w,mw,(kr _).mpr ⟨joint.sub pe.1 _ mw,k⟩⟩
  obtain ⟨S,ps,pre⟩ := lens_pos bits out view pos
  obtain ⟨w,u,x,y,mw,wz,mu,uw,hit,dx,my,xu,code,mv⟩ :=
    test K₀ (fun _ m => ((kr _).mp m).1) kp S ps
  have z := (ln.mp.2 _ wz).1
  have mz := axis_is_stream sy left z
  obtain ⟨read,eq⟩ := joint_axes sq left right ln jo joint.alg.1 sy wz mu uw my code mf
  refine ⟨V.app t w,rd w ((kr _).mp mw).2,?_,?_⟩
  · change M.mem (ι (V.app p (V.app t w))) A
    rw [← ev _ _ mu mz read]
    exact ((pre _).mp hit).2
  rw [eq]
  exact gr _ _ _ _ (bc.bits mu) (bc.full_word sc dx) (bc.code bk db dx mu xu)
    (bc.stream my) mv (bc.stream mz) (read_inverse bc of' mr inv mu mz read)

end
end IU11121.Spectra.FreshRows
