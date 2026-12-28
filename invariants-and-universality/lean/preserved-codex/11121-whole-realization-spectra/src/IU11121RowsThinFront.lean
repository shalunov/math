import IU11121RowsFrontDecision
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

def Through (V : ZFCModel.{0}) (κ : Measured.Kind) (N T A l : V.obj) :=
  ∀ x j, V.mem x T → Node V.toSets κ N x j → V.sub l j →
    ∃ v, V.mem v A ∧ V.sub v x

def CutFront (V : ZFCModel.{0}) (κ : Measured.Kind) (N T A l : V.obj) :=
  V.mem l V.omega ∧ V.sub A T ∧ Through V κ N T A l ∧
    (∀ v, V.mem v A → ∃ i, Node V.toSets κ N v i ∧ V.sub i l) ∧
    ∀ u v, V.mem u A → V.mem v A → V.sub u v → u = v

theorem labelled (tree : InternalTree.Tree V.toSets κ Φ N p T r) (mx : V.mem x T) :
    ∃ k, Node V.toSets κ N x k := by
  obtain ⟨k,n,g,P,_,nd,_⟩ := (tree.2.2 _ mx).2.2
  exact ⟨k,nd⟩

theorem length_sub (nu : Node V.toSets κ N u i) (nv : Node V.toSets κ N v j)
    (uv : V.sub u v) : V.sub i j := by
  obtain ⟨_,mu⟩ := nu.2.1
  obtain ⟨_,mv⟩ := nv.2.1
  exact fun _ h => (pair_domain mv (uv _ (mu.2 _ h).2)).1

theorem node_truncate (sc : Scale V.toSets Φ N) (nx : Node V.toSets κ N x j)
    (mi : V.mem i V.omega) (ij : V.sub i j) : ∃ y, Node V.toSets κ N y i ∧ V.sub y x := by
  obtain ⟨y,my,read⟩ := restrict_map (node_map sc nx) ij
  refine ⟨y,⟨mi,⟨_,my⟩,?_⟩,?_⟩
  · intro t mt
    rw [read _ mt]
    exact nx.2.2 _ (ij _ mt)
  intro z mz
  obtain ⟨t,mt,rfl⟩ := my.1 _ mz
  rw [read _ mt]
  exact ((node_map sc nx).2 _ (ij _ mt)).2

theorem thin_front (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (sub : V.sub B T) (th : Through V κ N T B l) (ml : V.mem l V.omega) :
    ∃ A h, CutFront V κ N T A h ∧ V.sub A B := by
  obtain ⟨k,nr⟩ := labelled tree tree.2.1
  let b : Iℕ V := ⟨l,ml⟩
  let a : Iℕ V := ⟨k,nr.1⟩
  let h : Iℕ V := b+a
  have lh : V.sub l h.val := ProductSpace.N.sub.mp (le_add_of_nonneg_right (a:=b) (ProductSpace.N.nonneg a))
  have kh : V.sub k h.val := ProductSpace.N.sub.mp (le_add_of_nonneg_left (a:=a) (ProductSpace.N.nonneg b))
  obtain ⟨A,read⟩ := V.cut B (push B (push N (V.env h.val)))
    (fun z => (∃ i, Node V.toSets κ (z 2) (z 0) i ∧ V.sub i (z 3)) ∧
      ∀ v, V.mem v (z 1) → V.sub v (z 0) → v = z 0) (by solveTree11121 std)
  have rr (x) : V.mem x A ↔ V.mem x B ∧ (∃ i, Node V.toSets κ N x i ∧ V.sub i h.val) ∧
      ∀ v, V.mem v B → V.sub v x → v = x := read x
  refine ⟨A,h.val,⟨h.num,fun _ m => sub _ ((rr _).mp m).1,?_,
    fun _ m => ((rr _).mp m).2.1,fun _ _ mu mv uv =>
      ((rr _).mp mv).2.2 _ ((rr _).mp mu).1 uv⟩,fun _ m => ((rr _).mp m).1⟩
  intro x j mx nx hj
  obtain ⟨y,ny,yx⟩ := node_truncate sc nx h.num hj
  have my := (tree.2.2 _ mx).2.1 y _ ny
    (node_compare sc nr ny nx (tree.2.2 _ mx).1 yx kh) yx
  obtain ⟨v,mv,vy⟩ := th _ _ my ny lh
  obtain ⟨i,nv⟩ := labelled tree (sub _ mv)
  obtain ⟨H,hh⟩ := V.cut V.omega (push B (push N (V.env y)))
    (fun z => ∃ v, V.mem v (z 1) ∧ Node V.toSets κ (z 2) v (z 0) ∧ V.sub v (z 3))
    (by solveTree11121 std)
  have rh (u) : V.mem u H ↔ V.mem u V.omega ∧
      ∃ v, V.mem v B ∧ Node V.toSets κ N v u ∧ V.sub v y := hh u
  obtain ⟨a,ma,minimal⟩ := V.laws.foundation H (nonempty_set ((rh _).mpr ⟨nv.1,v,mv,nv,vy⟩))
  obtain ⟨ma,u,mu,nu,uy⟩ := (rh _).mp ma
  refine ⟨u,(rr _).mpr ⟨mu,⟨_,nu,length_sub nu ny uy⟩,?_⟩, join_sub (V:=V) uy yx⟩
  intro t mt tu
  obtain ⟨c,nt⟩ := labelled tree (sub _ mt)
  let r₁ : Iℕ V := ⟨a,ma⟩
  let r₂ : Iℕ V := ⟨c,nt.1⟩
  have ac : r₁ ≤ r₂ := le_of_not_gt fun ca =>
    minimal _ (ProductSpace.N.lt.mp ca) ((rh _).mpr ⟨nt.1,t,mt,nt,join_sub (V:=V) tu uy⟩)
  have ut := node_compare sc nu nt nu (fun _ m => m) tu (ProductSpace.N.sub.mp ac)
  exact V.laws.ext _ _ fun _ => ⟨tu _,ut _⟩

theorem front_finite (sc : Scale V.toSets Φ N) (fr : CutFront V κ N T A l) :
    FiniteSet V A := by
  let h : Iℕ V := ⟨l,fr.1⟩
  obtain ⟨H,fh,all⟩ := node_height_bound sc (h+1)
  refine fin_sub fh ?_
  intro x mx
  obtain ⟨i,nd,il⟩ := fr.2.2.2.1 _ mx
  let j : Iℕ V := ⟨i,nd.1⟩
  exact all _ _ _ nd (ProductSpace.N.lt.mp (lt_of_le_of_lt
    (show j ≤ h from ProductSpace.N.sub.mpr il)
    (plus_incr _ ProductSpace.N.one_pos)))

end
end IU11121.Spectra.FreshRows
