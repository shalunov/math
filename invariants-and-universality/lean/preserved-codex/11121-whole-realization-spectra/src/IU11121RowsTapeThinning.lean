import IU11121RowsRichTape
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

theorem positive_refinement (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A)
    (live : ∀ x, V.mem x A → LiveTape V κ N p T x)
    (safe : ∀ x, V.mem x A → ∀ s, V.mem s T → MatchesTape V p T s x → ¬V.mem s B) :
    ∃ q U v, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U v ∧ Disjoint V.toSets U B := by
  obtain ⟨C,mc,more⟩ := field_more law pos
  obtain ⟨_,L,fl,ctl⟩ := (law.led.1 _).mp mc
  obtain ⟨u,early⟩ := tape_early sq fl
  obtain ⟨a,ma,high⟩ := nn _ (1:Iℕ V).num
  obtain ⟨_,_,i,_,_,_,_,nd,_⟩ := tree.2.2 _ tree.2.1
  let v : Iℕ V := ⟨i,nd.1⟩
  let j : Iℕ V := ⟨a,ma⟩
  let k := (u+v)+(j+2)
  have uv : u+v ≤ k := le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  have j2 : j+2 ≤ k := le_add_of_nonneg_left (ProductSpace.N.nonneg _)
  have uk := (le_add_of_nonneg_right (ProductSpace.N.nonneg v)).trans uv
  have vk := (le_add_of_nonneg_left (ProductSpace.N.nonneg u)).trans uv
  have jk := (le_add_of_nonneg_right (ProductSpace.N.nonneg 2)).trans j2
  have big := (le_add_of_nonneg_left (ProductSpace.N.nonneg j)).trans j2
  obtain ⟨I,fin,sub,cut,prev⟩ := clipped_cut sc sq κ k fl (by
    intro z mz
    obtain ⟨m,n,mm,e⟩ := early _ mz
    exact ⟨_,_,ProductSpace.N.sub.mp uk _ mm,e⟩)
  obtain ⟨h,D,mh,md,cy,rich⟩ :=
    more_cylinder std law pos.1 fin (law.field mc) (mono_controls ctl sub) more
  obtain ⟨x,mx,ax⟩ := more_witness law rich
  obtain ⟨s,ms,ns,matchX⟩ := (live _ ax).reaches std tree (α:=v) (β:=k) nd vk
  obtain ⟨U,q,rs,tr,ref⟩ := slice_tree tree ms
  have norm : MinNorm V q U (1:Iℕ V).val := by
    intro y l n d P my cp
    have kl := length_sub ns (cell_data tr my cp).1 (tr.2.2 _ my).1
    exact high _ _ _ _ _ ((rs.1 _).mp my).1 ((slice_cell rs my).mp cp)
      (join_sub (V:=V) (ProductSpace.N.sub.mp jk) kl)
  have root (w) (mw : V.mem w D) := shared_tape law.alg.1 fin.1 cy cut ns mx mw matchX
  obtain ⟨z,W,cond,rq,tz,no⟩ := cylinder_refinement std sc tr (slice_norms rs nn)
    norm ns big sq law pos.1 md rich fin prev mh cy
    (fun _ m h => (live _ h).on_slice sc tree rs ms (root _ m))
    (B:=B) (fun w m h y my t => safe w h y ((rs.1 _).mp my).1
      (MatchesTape.of_slice sc tree rs ms my (root _ m) t))
  exact ⟨z,W,s,cond,InternalTree.trans _ rq ref,tz,no⟩

theorem positive_thinning (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r) (nn : Norms V.toSets T p)
    (sq : V.Product V.omega V.omega J) (law : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ A)
    (live : ∀ x, V.mem x A → LiveTape V κ N p T x) :
    ∃ q U v, InternalTree.Condition V.toSets κ Φ N q ∧ InternalTree.Refines V.toSets q p ∧
      InternalTree.Tree V.toSets κ Φ N q U v ∧
      ∀ s, V.mem s U → ∃ x, V.mem x A ∧ MatchesTape V p T s x := by
  obtain ⟨B,h⟩ := V.cut T (push p (push T (V.env A)))
    (fun z => ¬∃ x, V.mem x (z 3) ∧ MatchesTape V (z 1) (z 2) (z 0) x)
    (by repeat' first | apply matchesTapeD std | apply D.neg | apply D.some | apply D.both | apply D.atom)
  obtain ⟨q,U,v,cq,ref,tr,no⟩ := positive_refinement std sc tree nn sq law pos live
    (B:=B) (fun x mx s _ m bad => ((h _).mp bad).2 ⟨x,mx,m⟩)
  exact ⟨q,U,v,cq,ref,tr,fun s ms => Classical.byContradiction (fun n => no s ms
    ((h _).mpr ⟨refined_domain tree tr ref _ ms,n⟩))⟩

end
end IU11121.Spectra.FreshRows
