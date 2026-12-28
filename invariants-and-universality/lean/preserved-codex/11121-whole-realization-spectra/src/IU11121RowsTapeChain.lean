import IU11121RowsTapeThinning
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
variable {R : V.obj} {side : Bool}

theorem tape_chain (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (mw : V.Map w K V.two) (ms : V.mem s T) (mv : V.mem v T)
    (ns : Node V.toSets κ N s k) (nv : Node V.toSets κ N v l)
    (hs : MatchesTape V p T s w) (hv : MatchesTape V p T v w) (kl : V.sub k l) :
    V.sub s v := by
  obtain ⟨a,nr⟩ := labelled tr tr.2.1
  have sm := node_map sc ns
  have vm := node_map sc nv
  have rs := (tr.2.2 _ ms).1
  have rv := (tr.2.2 _ mv).1
  obtain ⟨D₀,h⟩ := V.cut k (push s (V.env v))
    (fun z => ¬ V.app (z 1) (z 0) = V.app (z 2) (z 0)) (by solveTree11121 std)
  change ∀ i, V.mem i D₀ ↔ V.mem i k ∧ V.app s i ≠ V.app v i at h
  by_contra no
  have ne : D₀ ≠ V.empty := by
    intro e
    apply no
    intro z mz
    obtain ⟨i,mi,rfl⟩ := sm.1 _ mz
    have eq : V.app s i = V.app v i := by
      by_contra bad
      exact V.laws.empty_spec _ (e ▸ (h i).mpr ⟨mi,bad⟩)
    rw [eq];exact (vm.2 _ (kl _ mi)).2
  obtain ⟨i,m,first⟩ := V.laws.foundation _ ne
  obtain ⟨ik,bad⟩ := (h _).mp m
  let u : Iℕ V := ⟨i,V.omega_ord.1 _ ns.1 _ ik⟩
  let j : Iℕ V := ⟨k,ns.1⟩
  let b0 : Iℕ V := ⟨a,nr.1⟩
  have ai : V.sub a i := ProductSpace.N.sub.mp (show b0 ≤ u by
    apply le_of_not_gt
    intro lt
    have rr := ((node_map sc nr).2 _ (ProductSpace.N.lt.mp lt)).2
    exact bad ((map_at sm (rs _ rr)).trans (map_at vm (rv _ rr)).symm))
  have ub : V.sub i k := (ord_mem V.omega_ord ns.1).1 _ ik
  obtain ⟨t,nt,ts⟩ := node_truncate sc ns u.num ub
  have tv : V.sub t v := by
    intro z mz
    obtain ⟨b,mb,rfl⟩ := (node_map sc nt).1 _ mz
    have eq : V.app s b = V.app v b := by
      by_contra n
      exact first _ mb ((h _).mpr ⟨ub _ mb,n⟩)
    have a' := map_at sm (ts _ mz)
    rw [← a',eq]
    exact (vm.2 _ (kl _ (ub _ mb))).2
  have rt := node_compare sc nr nt ns rs ts ai
  have mt := (tr.2.2 _ ms).2.1 _ _ nt rt ts
  have child (x h) (mx : V.mem x T) (nx : Node V.toSets κ N x h)
      (tx : V.sub t x) (le : V.sub (V.succ i) h) :
      ∃ y, Child V.toSets κ N T t i y ∧ V.sub y x := by
    obtain ⟨y,ny,yx⟩ := node_truncate sc nx (V.laws.infinity.1.2 _ u.num) le
    have ty := node_compare sc nt ny nx tx yx (fun _ z => (V.mem_succ _ _).mpr (.inl z))
    have my := (tr.2.2 _ mx).2.1 _ _ ny (join_sub (V:=V) rt ty) yx
    exact ⟨y,⟨my,ny,ty⟩,yx⟩
  have si : V.sub (V.succ i) k := by
    rw [show V.succ i = (u+1).val from (next_val u).symm]
    exact ProductSpace.N.sub.mp (step_le.mpr (show u < j from ProductSpace.N.lt.mpr ik))
  obtain ⟨x,cx,xs⟩ := child _ _ ms ns ts si
  obtain ⟨y,cy,yv⟩ := child _ _ mv nv tv (join_sub (V:=V) si kl)
  obtain ⟨_,_,b,n,g,P,cell,nd,_⟩ := tr.2.2 _ mt
  obtain rfl := node_level nd nt
  obtain rfl := tape_unique sc tr mt cell mw cx cy (hs.initial xs) (hv.initial yv)
  have e := ((node_map sc cx.2.1).2 _ ((V.mem_succ _ _).mpr (.inr rfl))).2
  exact bad ((map_at sm (xs _ e)).trans (map_at vm (yv _ e)).symm)

end
end IU11121.Spectra.FreshRows
