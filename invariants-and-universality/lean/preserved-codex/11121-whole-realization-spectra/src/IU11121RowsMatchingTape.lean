import IU11121RowsFreeBalance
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

def MatchesTape (V : ZFCModel.{0}) (p T s w : V.obj) :=
  ∀ t i n g P y, V.mem t T → V.sub t s → InternalTree.Cell V.toSets p t i n g P →
    V.atPair s i y → FreeRow V i g y w

theorem matchesTapeD (std : StandardApp V) (p T s w : Nat) :
    V.D (fun z => MatchesTape V (z p) (z T) (z s) (z w)) := by
  unfold MatchesTape
  repeat' first | apply freeRowD | apply codeCell std | apply D.sub | apply D.atPair |
    apply D.atom | apply D.every | apply D.imp

theorem MatchesTape.initial (m : MatchesTape V p T s w) (sub : V.sub v s) :
    MatchesTape V p T v w :=
  fun _ _ _ _ _ _ t l c k => m _ _ _ _ _ _ t (join_sub (V:=V) l sub) c (sub _ k)

theorem MatchesTape.before (m : MatchesTape V p T s w) (nd : Node V.toSets κ N s k)
    (eq : BelowRow V k w x) : MatchesTape V p T s x := by
  obtain ⟨_,ms⟩ := nd.2.1
  intro t i n g P y mt sub c a j b u d
  exact (eq i j b (pair_domain ms a).1).mp (m _ _ _ _ _ _ mt sub c a j b u d)

theorem tape_root (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (w : V.obj) : MatchesTape V p T r w := by
  intro t i n g P y mt sub c a
  have e := sub_eq (V:=V) sub (tree.2.2 _ mt).1
  subst t
  obtain ⟨nd,_⟩ := cell_data tree tree.2.1 c
  obtain ⟨_,mr⟩ := nd.2.1
  have ii := (pair_domain mr a).1
  exact (lt_irrefl (number V i) (ProductSpace.N.lt.mpr (by rw [num_recover nd.1];exact ii))).elim

theorem tape_child (sc : Scale V.toSets Φ N) (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (c : InternalTree.Cell V.toSets p s k n g P)
    (cv : Child V.toSets κ N T s k v) :
    MatchesTape V p T v w ↔ MatchesTape V p T s w ∧ FreeRow V k g (V.app v k) w := by
  obtain ⟨nd,_,_⟩ := cell_data tree ms c
  have mv := node_map sc cv.2.1
  have kv := (V.mem_succ k k).mpr (.inr rfl)
  refine ⟨fun m => ⟨m.initial cv.2.2,m _ _ _ _ _ _ ms cv.2.2 c (mv.2 _ kv).2⟩,?_⟩
  rintro ⟨m,h⟩ t i l a Q y mt sub e p'
  have nt := (cell_data tree mt e).1
  rcases (V.mem_succ _ _).mp (pair_domain mv p').1 with ik|rfl
  · have ts := node_compare sc nt nd cv.2.1 sub cv.2.2 ((ord_mem V.omega_ord nd.1).1 _ ik)
    have sy := ((node_map sc nd).2 _ ik).2
    have eq := (map_at mv (cv.2.2 _ sy)).symm.trans (map_at mv p')
    exact m _ _ _ _ _ _ mt ts e (eq ▸ sy)
  have eq := sub_eq (V:=V) (node_compare sc nt nd cv.2.1 sub cv.2.2 (fun _ m => m))
    (node_compare sc nd nt cv.2.1 cv.2.2 sub (fun _ m => m))
  subst t
  obtain ⟨_,_,rfl,_⟩ := cell_unique c e
  rwa [← map_at mv p']

theorem tape_unique (sc : Scale V.toSets Φ N) (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (c : InternalTree.Cell V.toSets p s k n g P)
    (mw : V.Map w K V.two) (cv : Child V.toSets κ N T s k v)
    (cu : Child V.toSets κ N T s k u)
    (fv : MatchesTape V p T v w) (fu : MatchesTape V p T u w) : v = u := by
  obtain ⟨nd,cr,pos⟩ := cell_data tree ms c
  obtain ⟨mv,gv⟩ := cr.2.2.2.2.1 _ ((pos _).mpr ⟨v,cv,rfl⟩)
  obtain ⟨mu,gu⟩ := cr.2.2.2.2.1 _ ((pos _).mpr ⟨u,cu,rfl⟩)
  exact child_unique sc nd cv cu (FreeRow.unique mv mu gv gu mw
    (((tape_child sc tree ms c cv).mp fv).2) (((tape_child sc tree ms c cu).mp fu).2))

end
end IU11121.Spectra.FreshRows
