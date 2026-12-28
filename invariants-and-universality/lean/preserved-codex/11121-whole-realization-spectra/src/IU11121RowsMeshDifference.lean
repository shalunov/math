import IU11121RowsMeshCells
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

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem mesh_difference (sig : Sigma V.toSets i b)
    (mf : V.Map f i u) (mg : V.Map g i v) (mh : V.Map h i w)
    (tf : CutTests V i b f) (tg : CutTests V i b g)
    (add : ∀ x, V.mem x i →
      Cut V.toSets (V.app f x) ∧ Cut V.toSets (V.app h x) ∧ Cut V.toSets (V.app g x) ∧
      Add V.toSets (V.app f x) (V.app h x) (V.app g x)) : CutTests V i b h := by
  intro q
  obtain ⟨a,ha⟩ := V.cut i (push h (V.env q))
    (fun s => ∃ t, V.atPair (s 1) (s 0) t ∧ V.mem (s 2) t) (by sets16410)
  have read (x) : V.mem x a ↔ V.mem x i ∧ V.mem q (V.app h x) :=
    (ha _).trans (and_congr_right fun mx =>
      ⟨fun ⟨_,e,k⟩ => (map_at mh e).symm ▸ k,fun k => ⟨_,(mh.2 _ mx).2,k⟩⟩)
  refine ⟨a,?_,read⟩
  obtain ⟨P,sq⟩ := V.cartesian V.omega V.omega
  obtain ⟨J,cj⟩ := V.cartesian V.omega P
  have sm := prod_size (V := V) ⟨V.omega_card,.inl rfl⟩ cj (V.refl_bound _) (V.omega_square sq)
  obtain ⟨T,hT⟩ := V.relate J b (push i (push f (push g (V.env a))))
    (fun s => MeshEvent V (s 2) (s 3) (s 4) (s 0) (s 1) ∧ V.sub (s 1) (s 5))
    ((dMeshEvent V 5 6 7 0 1).both (D.sub V 1 8))
  change V.Rel J b T (fun j s => MeshEvent V i f g j s ∧ V.sub s a) at hT
  apply union_index sig sm hT (fun _ _ _ _ m n => mesh_unique m.1 n.1)
  intro x
  refine ⟨?_,fun ⟨_,_,_,_,h,m⟩ => h.2 _ m⟩
  intro hit
  obtain ⟨mx,hq⟩ := (read x).mp hit
  obtain ⟨ca,cb,cd,ab⟩ := add x mx
  obtain ⟨m,pm,ev⟩ := mesh_witness ca cb cd ab hq
  let n := idx V (V.app f x) m
  let l := idx V (V.app g x) m
  obtain ⟨A,mA,hA⟩ := measurable_cell sig mf tf m.val n.num
  obtain ⟨B,mB,hB⟩ := measurable_cell sig mg tg m.val l.num
  obtain ⟨e,me,cap⟩ := cap_meas sig mA mB
  have ra := (cell_iff mf).mp hA
  have rb := (cell_iff mg).mp hB
  have code := (prod_mem cj).mpr ⟨m.num,(prod_mem sq).mpr ⟨n.num,l.num⟩⟩
  refine ⟨_,_,code,me,⟨⟨_,_,_,_,_,_,rfl,rfl,hA,hB,cap⟩,?_⟩,(cap _).mpr
    ⟨(ra _).mpr ⟨mx,idx_spec ca pm⟩,(rb _).mpr ⟨mx,idx_spec cd pm⟩⟩⟩
  intro z mz
  obtain ⟨za,zb⟩ := (cap _).mp mz
  obtain ⟨mi,gn⟩ := (ra _).mp za
  have gl := ((rb _).mp zb).2
  obtain ⟨cx,cy,cz,xy⟩ := add z mi
  exact (read _).mpr ⟨mi,ev _ _ _ cx cy cz xy (grid_eq (A := n) cx pm gn) (grid_eq (A := l) cz pm gl)⟩

end
end IU11121.Spectra.FreshRows
