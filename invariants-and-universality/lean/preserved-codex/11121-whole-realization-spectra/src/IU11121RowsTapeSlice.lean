import IU11121RowsTapeCut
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

theorem MatchesTape.on_slice (rs : RootSlice V T p s U q)
    (m : MatchesTape V p T v w) : MatchesTape V q U v w :=
  fun _ _ _ _ _ _ mt sub e a => m _ _ _ _ _ _ ((rs.1 _).mp mt).1 sub ((slice_cell rs mt).mp e) a

theorem MatchesTape.of_slice (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (rs : RootSlice V T p s U q) (ms : V.mem s T) (mv : V.mem v U)
    (root : MatchesTape V p T s w) (m : MatchesTape V q U v w) :
    MatchesTape V p T v w := by
  obtain ⟨tv,sv⟩ := (rs.1 _).mp mv
  obtain ⟨_,_,k,_,_,_,_,nd,_⟩ := tr.2.2 _ ms
  obtain ⟨_,_,j,_,_,_,_,nv,_⟩ := tr.2.2 _ tv
  intro t i n g P y mt sub e a
  by_cases ik : V.mem i k
  · have nt := (cell_data tr mt e).1
    have ts := node_compare sc nt nd nv sub sv ((ord_mem V.omega_ord nd.1).1 _ ik)
    have sy := ((node_map sc nd).2 _ ik).2
    have eq := (map_at (node_map sc nv) (sv _ sy)).symm.trans (map_at (node_map sc nv) a)
    exact root _ _ _ _ _ _ mt ts e (eq ▸ sy)
  have nt := (cell_data tr mt e).1
  have ki : V.sub k i := by
    rcases V.omega_ord.2.2 _ _ nd.1 nt.1 with eq|h|h
    · rw [eq];exact fun _ m => m
    · exact (ord_mem V.omega_ord nt.1).1 _ h
    exact (ik h).elim
  have tu := (rs.1 _).mpr ⟨mt,node_compare sc nd nt nv sv sub ki⟩
  exact m _ _ _ _ _ _ tu sub ((slice_cell rs tu).mpr e) a

theorem LiveTape.on_slice (sc : Scale V.toSets Φ N)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (rs : RootSlice V T p s U q) (ms : V.mem s T)
    (root : MatchesTape V p T s w) (live : LiveTape V κ N p T w) :
    LiveTape V κ N q U w := by
  intro v k mv nd tape
  obtain ⟨x,c,h⟩ := live _ _ ((rs.1 _).mp mv).1 nd (MatchesTape.of_slice sc tr rs ms mv root tape)
  exact ⟨_,(slice_child rs mv).mpr c,h.on_slice rs⟩

theorem LiveTape.reaches (std : StandardApp V)
    (tr : InternalTree.Tree V.toSets κ Φ N p T r)
    (nd : Node V.toSets κ N r α.val) (live : LiveTape V κ N p T w)
    (le : α ≤ β) : ∃ s, V.mem s T ∧ Node V.toSets κ N s β.val ∧ MatchesTape V p T s w := by
  obtain ⟨d,e⟩ := internal_gap le
  have ind := V.induct (push T (push N (push p (push w (V.env α.val)))))
    (fun z => ∃ i s, NatAdd V.toSets (z 5) (z 0) i ∧ V.mem s (z 1) ∧
      Node V.toSets κ (z 2) s i ∧ MatchesTape V (z 3) (z 1) s (z 4))
    (by repeat' first | apply matchesTapeD std | apply codeNode std | apply codeNatAdd | apply D.some | apply D.both | apply D.atom)
  have h : ∀ j, V.mem j V.omega → ∃ i s, NatAdd V.toSets α.val j i ∧ V.mem s T ∧
      Node V.toSets κ N s i ∧ MatchesTape V p T s w := by
    apply ind
    · exact ⟨_,r,(add_iff (A:=α) (B:=0)).mpr (by rw [add_zero]),tr.2.1,nd,tape_root tr _⟩
    rintro j mj ⟨i,s,sum,m,ns,hit⟩
    let t : Iℕ V := ⟨j,mj⟩
    obtain ⟨v,cv,hv⟩ := live _ _ m ns hit
    refine ⟨V.succ i,v,?_,cv.1,cv.2.1,hv⟩
    rw [show i = (α+t).val from (add_iff (A:=α) (B:=t)).mp sum,← next_val]
    change NatAdd V.toSets α.val (V.succ t.val) _
    rw [← next_val,add_iff,add_assoc]
  obtain ⟨i,s,sum,m,ns,ok⟩ := h d.val d.num
  have eq := (add_iff (A:=α) (B:=d)).mp sum
  rw [← e] at eq
  subst i
  exact ⟨_,m,ns,ok⟩

end
end IU11121.Spectra.FreshRows
