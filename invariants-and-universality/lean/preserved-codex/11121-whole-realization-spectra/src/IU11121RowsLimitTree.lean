import IU11121RowsLevelAgreement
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

theorem shorter_mem (sc : Scale V.toSets Φ N)
    (ns : Node V.toSets κ N s k) (nv : Node V.toSets κ N v j) (vs : V.sub v s)
    {L : Iℕ V} (mk : V.mem k L.val) : V.mem j L.val := by
  let a : Iℕ V := ⟨k,ns.1⟩
  let b : Iℕ V := ⟨j,nv.1⟩
  have ba : b ≤ a := ProductSpace.N.sub.mpr fun i mi =>
    (pair_domain (node_map sc ns) (vs _ ((node_map sc nv).2 _ mi).2)).1
  exact ProductSpace.N.lt.mp (lt_of_le_of_lt ba (show a < L from ProductSpace.N.lt.mpr mk))

theorem limit_tree (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (approx : ApproxTree V κ Φ N r q) :
    ∃ U, InternalTree.Tree V.toSets κ Φ N q U r := by
  obtain ⟨U,mq,nodes⟩ := approximate_map std sc approx
  refine ⟨U,⟨_,mq⟩,?_,?_⟩
  · obtain ⟨_,_,tree,_⟩ := approx.2 0
    obtain ⟨_,_,k,_,_,_,_,nd,_⟩ := tree.2.2 _ tree.2.1
    obtain ⟨_,_,tr,eq⟩ := approx.2 (upto V k)
    obtain ⟨_,mp⟩ := tr.1
    exact (match_domain mp mq eq nd (upto_mem nd.1)).mp tr.2.1
  intro s ms
  obtain ⟨k,nd⟩ := nodes s ms
  let L := upto V (V.succ k)
  obtain ⟨p,T,tr,eq⟩ := approx.2 L
  obtain ⟨_,mp⟩ := tr.1
  have next : V.mem (V.succ k) L.val := upto_mem (V.laws.infinity.1.2 _ nd.1)
  have mk : V.mem k L.val := (ord_mem V.omega_ord L.num).1 _ next _ ((V.mem_succ _ _).mpr (.inr rfl))
  have mt := (match_domain mp mq eq nd mk).mpr ms
  obtain ⟨rs,close,j,n,g,P,cell,nj,cr,pos⟩ := tr.2.2 _ mt
  obtain rfl := node_level nd nj
  refine ⟨rs,?_,k,n,g,P,?_,nd,cr,?_⟩
  · intro v i nv rv vs
    exact (match_domain mp mq eq nv (shorter_mem sc nd nv vs mk)).mp (close _ _ nv rv vs)
  · exact (match_value mp mq eq nd mk ms).symm.trans cell
  intro w
  rw [pos]
  exact exists_congr fun v => and_congr_left fun _ => match_child mp mq eq next

end
end IU11121.Spectra.FreshRows
