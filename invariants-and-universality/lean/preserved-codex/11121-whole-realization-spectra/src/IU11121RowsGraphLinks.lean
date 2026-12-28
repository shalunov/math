import IU11121RowsGraphObstructions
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

theorem graph_next_link (tree : InternalTree.Tree V.toSets .star Φ N p T r) {a k : Iℕ V} (ob : GraphObstructions V N T a.val h L X Y B)
    (mx : V.mem x X) (my : V.mem y Y) (mz : V.mem z Y)
    (cv : Child V.toSets .star N T s k.val v)
    (bit : V.mem k.val a.val → V.app (V.app v k.val) (V.app x k.val) = V.app y k.val)
    (keep : ∀ i, V.mem i a.val → i ≠ k.val → V.app y i = V.app z i) :
    LocalLink V T v (V.app (V.app B k.val) (V.ordered x y))
      (V.app (V.app B (k+1).val) (V.ordered x z)) := by
  intro t mt vt bad
  refine (ob _ _ _ _ (k+1).num mx mz).mpr ⟨mt,?_⟩
  rcases ((ob _ _ _ _ k.num mx my).mp bad).2 with b|⟨i,w,mi,le,at',ne⟩
  · exact .inl b
  by_cases e : i = k.val
  · subst i
    obtain ⟨_,mv⟩ := cv.2.1.2.1
    have mk : V.mem k.val (V.succ k.val) := (V.mem_succ _ _).mpr (.inr rfl)
    have te := vt _ (mv.2 _ mk).2
    have wv : w = V.app v k.val := by
      have nx : ∃ j, Node V.toSets .star N t j := labelled tree mt
      obtain ⟨_,_,⟨_,m⟩,_⟩ := nx
      exact (map_at m at').symm.trans (map_at m te)
    exact (ne (wv.symm ▸ bit mi)).elim
  let j : Iℕ V := ⟨i,V.omega_ord.1 _ a.num _ mi⟩
  have lt : k < j := lt_of_le_of_ne (ProductSpace.N.sub.mpr le)
    (fun t => e (congrArg Subtype.val t.symm))
  exact .inr ⟨i,w,mi,ProductSpace.N.sub.mp (step_le.mpr lt),at',fun h => ne
    (h.trans (keep _ mi e).symm)⟩

theorem graph_fresh {k h : Iℕ V}
    (ob : GraphObstructions V N T a h.val L X Y B) (pr : V.Product X Y J)
    (nd : Node V.toSets .star N s k.val) (lt : k < h) (j) (mj : V.mem j J) :
    ¬ V.mem s (V.app (V.app B k.val) j) := by
  obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
  intro m
  rcases ((ob _ _ _ _ k.num mx my).mp m).2 with ⟨nh,_⟩|⟨i,w,_,le,sw,_⟩
  · exact lt.ne (ProductSpace.N.ext (node_level nd nh))
  obtain ⟨_,ms⟩ := nd.2.1
  have mi := (pair_domain ms sw).1
  have ni := V.omega_ord.1 _ k.num _ mi
  exact lt_irrefl (number V i) (ProductSpace.N.lt.mpr (by rw [num_recover ni];exact le _ mi))

theorem graph_terminal {a h : Iℕ V}
    (labels : HalfLabels V .star N T h.val X L) (ob : GraphObstructions V N T a.val h.val L X Y B)
    (pr : V.Product X Y J) (fy : FiniteSet V Y) (ah : a ≤ h)
    (sc : Scale V.toSets Φ N) :
    TerminalRows V .star N T (V.app B h.val) J h.val 1 := by
  intro s ms ns
  obtain ⟨sub,sz⟩ := labels.2 _ ms ns
  obtain ⟨G,pg⟩ := V.cartesian (V.app L s) Y
  refine ⟨G,?_,?_,?_⟩
  · intro j mj
    obtain ⟨x,y,mx,my,e⟩ := (pg _).mp mj
    exact (pr _).mpr ⟨x,y,sub _ mx,my,e⟩
  · rw [prod_count labels.1 fy pr,prod_count (fin_sub labels.1 sub) fy pg,mul_one]
    exact (mul_le_mul_of_nonneg_right sz (ProductSpace.N.nonneg _)).trans_eq (by ring)
  intro j mj t _ st bad
  obtain ⟨x,y,mx,my,rfl⟩ := (pg _).mp mj
  rcases ((ob _ _ _ _ h.num (sub _ mx) my).mp bad).2 with ⟨nt,no⟩|⟨i,w,mi,le,_⟩
  · have ts := node_compare sc nt ns nt (fun _ m => m) st (fun _ m => m)
    exact no ((V.laws.ext _ _ fun _ => ⟨st _,ts _⟩) ▸ mx)
  have ni := V.omega_ord.1 _ a.num _ mi
  exact lt_irrefl (number V i) (ProductSpace.N.lt.mpr
    (by rw [num_recover ni];exact le _ (ProductSpace.N.sub.mp ah _ mi)))

end
end IU11121.Spectra.FreshRows
