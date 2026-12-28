import IU11121RowsPossibleWord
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

def NameTable (P : Presentation O) (N τ E : V.obj) :=
  ∀ q x, V.atPair E q x ↔ O.valid q ∧ ∃ i w, V.mem i V.omega ∧ DigitWord V N i w ∧
    V.sub x w ∧ PossibleMember V P.carrier P.edges q τ w

theorem name_table (std : StandardApp V) (P : Presentation O) (N τ : V.obj) :
    ∃ E, NameTable P N τ E := by
  obtain ⟨B,pr⟩ := V.cartesian V.omega V.omega
  obtain ⟨E,rr⟩ := V.relate P.carrier (V.power B) (push N (push P.carrier (push P.edges (V.env τ))))
    (fun z => ∃ i w, V.mem i V.omega ∧ DigitWord V (z 2) i w ∧ V.sub (z 1) w ∧
      PossibleMember V (z 3) (z 4) (z 0) (z 5) w)
    (by
      unfold DigitWord
      repeat' first | apply dPossibleMember | apply D.sub | apply liftgraph | apply D.every |
        apply D.some | apply D.both | apply D.imp | apply liftatom | apply tApp std | apply tIndex | apply tOmega)
  refine ⟨E,?_⟩
  intro q x
  constructor
  · intro m
    obtain ⟨a,b,ma,mb,eq⟩ := rr.1 _ m
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨(P.valid _).mp ma,(rr.2 _ _ ma mb).mp m⟩
  rintro ⟨vq,h⟩
  apply (rr.2 _ _ ((P.valid _).mpr vq) _).mpr h
  obtain ⟨i,w,mi,dw,xw,_⟩ := h
  apply (V.laws.power_spec _ _).mpr
  intro z mz
  obtain ⟨j,mj,rfl⟩ := dw.1.1 _ (xw _ mz)
  exact (pr _).mpr ⟨_,_,V.omega_ord.1 _ mi _ mj,(dw.1.2 _ mj).1,rfl⟩

theorem table_legal (tab : NameTable M₀ N τ E) : LegalWords V N E := by
  intro q x i _ mx ex
  obtain ⟨_,j,w,_,dw,xw,_⟩ := (tab _ _).mp ex
  refine ⟨mx,?_⟩
  intro t mt
  have edge := xw _ (mx.2 _ mt).2
  rw [← map_at dw.1 edge]
  exact dw.2 _ (pair_domain dw.1 edge).1

theorem table_closed (tab : NameTable M₀ N τ E) : PrefixClosed V E := by
  intro q v u _ _ eu _ _ vu
  obtain ⟨vq,j,w,mj,dw,uw,m⟩ := (tab _ _).mp eu
  exact (tab _ _).mpr ⟨vq,j,w,mj,dw,fun _ t => uw _ (vu _ t),m⟩

theorem table_stable [Countable V.obj] {P : Presentation (InternalTree.order V.toSets κ Φ N)}
    (tab : NameTable P N τ E) : StableWords V κ Φ N E := by
  intro p q v cp cq qp ev
  obtain ⟨_,j,w,mj,dw,vw,m⟩ := (tab _ _).mp ev
  obtain ⟨G,g,mq,h⟩ := (possible_member P cq).mp m
  exact (tab _ _).mpr ⟨cp,j,w,mj,dw,vw,(possible_member P cp).mpr
    ⟨G,g,g.weaker _ mq _ ⟨cq,cp,qp⟩,h⟩⟩

end
end IU11121.Spectra.FreshRows
