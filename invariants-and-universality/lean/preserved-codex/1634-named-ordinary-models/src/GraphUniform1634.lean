import FrameUniversal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

theorem graph_uniform (B : Ground M l) {a b c t H : ZFSet.{u}} (v : Levels M l a b c t)
    {P : InternalForcing M} (d : ClosedIn P) (hm : H ∈ M) (hn : HereditaryName P H) :
    ∃ τ ∈ M, HereditaryName P τ ∧ ∀ G, Generic P G → NoCollapse P G b →
      GraphUniversal (extension P G) b (val P G H) →
      UniversalSquare (extension P G) b (val P G τ) := by
  have s := (v.steps B).2.1
  have k := s.square B
  have bm := k.mem
  obtain ⟨S,seq,X,xm,x,_⟩ := s.sequences B
  obtain ⟨C,cm,color⟩ := real_palette B v
  obtain ⟨L,lm,left⟩ := k.mul B bm seq.1 (B.idBound bm) ⟨X,xm,x⟩
  obtain ⟨R,rm,right⟩ := k.bound
  obtain ⟨I,im,J,jm,sides⟩ := sides_exist B k
  obtain ⟨F,ch⟩ := s.charts B
  obtain ⟨Y,ym,y⟩ := s.base.mul B s.base.mem (B.space.prod s.base.mem s.base.mem)
    (B.idBound s.base.mem) s.base.bound
  obtain ⟨Z,zm,z⟩ := B.idBound bm
  obtain ⟨τ,tm,tn,n⟩ := graph_table_name B bm seq.1 cm lm rm hm hn
  refine ⟨_,tm,tn,?_⟩
  intro G g no graph
  have inc := stock_in_extension P g B.axioms.basic
  have frame : CodingFrame (extension P G) b S C L R :=
    ⟨d.sequences B g bm seq,color,left,right⟩
  have cut : ¬ Below (extension P G) b a := by
    rintro ⟨W,w,f⟩
    obtain ⟨σ,m,e,rfl⟩ := (mem_extension P G W).mp w
    exact no a s.next.1 _ m e f
  have table := (mem_extension P G _).mpr ⟨_,tm,tn,rfl⟩
  rw [n G g] at table ⊢
  exact frame_universal (generic_space B.axioms g) frame (inc B.nat) (inc cm) (inc lm)
    (inc rm) (k.nat omega_zero) (charts_extend inc ch B.space) s.base.inf.1.1
    ⟨_,inc ym,y⟩ cut ⟨_,inc zm,z⟩ sides (inc im) (inc jm) graph table

end IU1634.Internal
