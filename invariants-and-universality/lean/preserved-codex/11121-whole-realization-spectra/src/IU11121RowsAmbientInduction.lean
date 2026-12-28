import IU11121RowsAmbientLevel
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

theorem ambient_terminal (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (ms : V.mem s T) (nd : Node V.toSets κ N s l) :
    Survives V κ Φ N p B l s (1:Iℕ V).val (1:Iℕ V).val := by
  obtain ⟨U,q,rs,tq,qp⟩ := slice_tree tree ms
  have above (x k) (mx : V.mem x U) (nx : Node V.toSets κ N x k) (mk : V.mem k l) : False := by
    have bad := length_sub nd nx (((rs.1 _).mp mx).2) k mk
    exact lt_irrefl (number V k) (ProductSpace.N.lt.mpr (by rw [num_recover nx.1];exact bad))
  refine .inr ⟨q,U,⟨tq,qp,?_,fun x k mx nx mk => (above x k mx nx mk).elim⟩,?_⟩
  · intro x k n g P mx cell
    have nn := (cell_data tq mx cell).2.1.1
    let a : Iℕ V := ⟨n,nn⟩
    exact ⟨n,g,P,_,(slice_cell rs mx).mp cell,plus_spec a 1,
      ProductSpace.N.sub.mp (plus_incr a ProductSpace.N.one_pos).le⟩
  apply (attain_read tq.2.1).mpr
  obtain ⟨f,mf,ev⟩ := fixed_map (1:Iℕ V).num U
  refine ⟨f,(1:Iℕ V).val,⟨mf,(1:Iℕ V).num,ProductSpace.N.pos.mp ProductSpace.N.one_pos,
    fun _ m => by rw [ev _ m];exact fun _ t => t,?_⟩,by rw [ev _ tq.2.1]⟩
  intro x k n g P mx cell mk
  exact (above x k mx (cell_data tq mx cell).1 mk).elim

theorem ambient_last (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {l : Iℕ V} (ct : AmbientCount V κ N p T B f g l.val) :
    AmbientLevel V κ Φ N p T B l.val f g l.val := by
  refine ⟨(1:Iℕ V).val,V.empty,(numbers_iff (a:=0) (b:=1) (e:=0) (d:=0) (t:=0)).mpr
    ⟨ProductSpace.N.one_pos,by ring,by rw [mul_zero];exact ProductSpace.N.nonneg _⟩,?_⟩
  intro s ms nd
  refine ⟨_,_,(1:Iℕ V).val,(ct.good.2 _ ms).2,(ct.all.2 _ ms).2,?_⟩
  rw [← num_recover (ct.good.2 _ ms).1,← num_recover (ct.all.2 _ ms).1]
  apply (ambient_credit_iff (e:=0) (x:=amountAt V f s) (y:=amountAt V g s)).mpr
  exact ⟨le_rfl,ambient_terminal tree ms nd,by rw [add_zero,mul_one,mul_one];exact ct.cap _ ms⟩

theorem ambient_induction (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (norm : MinNorm V p T (1:Iℕ V).val)
    {k l : Iℕ V} (ct : AmbientCount V κ N p T B f g l.val) (below : k ≤ l) :
    AmbientLevel V κ Φ N p T B l.val f g k.val := by
  have ind := V.induct
    (push Φ (push N (push p (push T (push B (push l.val (push f (push g (V.env V.omega)))))))))
    (fun z => ∀ j, V.mem j (z 9) → NatAdd V.toSets j (z 0) (z 6) →
      AmbientLevel V κ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) j)
    (by repeat' first | apply dAmbientLevel std | apply codeNatAdd | apply D.every | apply D.imp | apply D.atom)
  obtain ⟨w,eq⟩ := internal_gap below
  refine ind ?_ ?_ _ w.num k.val k.num ((add_iff (A:=k) (B:=w)).mpr (congrArg Subtype.val eq))
  · intro j mj sum
    let a : Iℕ V := ⟨j,mj⟩
    have le := (add_iff (A:=a) (B:=0)).mp sum
    rw [add_zero] at le
    have sj : j = l.val := le.symm
    subst j
    exact ambient_last tree ct
  intro i mi ih j mj sum
  let a : Iℕ V := ⟨j,mj⟩
  let b : Iℕ V := ⟨i,mi⟩
  change NatAdd V.toSets a.val (V.succ b.val) l.val at sum
  rw [← next_val,add_iff] at sum
  have eq' : l = a+1+b := by
    rw [show l = a+(b+1) from ProductSpace.N.ext sum]
    ring
  have le : a+1 ≤ l := by rw [eq'];exact le_add_of_nonneg_right (ProductSpace.N.nonneg _)
  exact ambient_prev std sc tree norm ct (ProductSpace.N.lt.mp (step_le.mp le))
    (ih _ (a+1).num ((add_iff (A:=a+1) (B:=b)).mpr (congrArg Subtype.val eq')))

end
end IU11121.Spectra.FreshRows
