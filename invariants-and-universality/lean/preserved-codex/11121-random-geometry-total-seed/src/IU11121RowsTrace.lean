import IU11121RowsStability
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

def Probe (V : ZFCModel.{0}) (f d s x : V.obj) :=
  ∀ j q, V.mem j d → V.atPair f j q → (V.mem j s ↔ V.mem q x)

theorem probe_exists (list : Lists V L) (mf : V.Map f V.omega Q)
    (hd : V.mem d V.omega) (x : V.obj) :
    ∃ s, V.mem s L ∧ Probe V f d s x := by
  obtain ⟨s,hs⟩ := V.cut d (push f (V.env x))
    (fun z => ∃ q, V.atPair (z 1) (z 0) q ∧ V.mem q (z 2)) (by sets16410)
  have md := (list d).mpr ⟨V.omega_ord.1 _ hd,finite_num V hd⟩
  refine ⟨s,list.sub md (fun _ m => ((hs _).mp m).1),?_⟩
  intro j q mj e
  rw [hs]
  refine ⟨?_,fun m => ⟨mj,q,e,m⟩⟩
  rintro ⟨_,r,h,m⟩
  exact ((map_at mf h).symm.trans (map_at mf e)) ▸ m

theorem probe_lift (R : RandomOver V W k) (mf : V.Map f V.omega Q)
    (hd : V.mem d V.omega) {x : W.obj} :
    Probe W (R.old f) (R.old d) (R.old s) x ↔
      ∀ j, V.mem j d → (V.mem j s ↔ W.mem (R.old (V.app f j)) x) := by
  constructor
  · intro pr j hj
    exact (lift_mem R _ _).symm.trans
      (pr _ _ ((lift_mem R _ _).mpr hj) ((lift_edge R _ _ _).mpr
        (mf.2 _ (V.omega_ord.1 _ hd _ hj)).2))
  intro pr j q mj e
  obtain ⟨a,ha,rfl⟩ := (R.membership _ _).mp mj
  rw [← map_at (lift_map R mf).1 e,(lift_map R mf).2 _ (V.omega_ord.1 _ hd _ ha),lift_mem]
  exact pr _ ha

def Near {V W W' : ZFCModel.{0}} {k l : V.obj}
    (R : RandomOver V W k) (R' : RandomOver V W' l)
    (f d : V.obj) (x : W.obj) (x' : W'.obj) :=
  ∀ j, V.mem j d → (W.mem (R.old (V.app f j)) x ↔ W'.mem (R'.old (V.app f j)) x')

theorem probe_near (mf : V.Map f V.omega Q) (hd : V.mem d V.omega)
    (hx : Probe W (R.old f) (R.old d) (R.old s) x₁) :
    Probe W' (R'.old f) (R'.old d) (R'.old s) x₂ ↔ Near R R' f d x₁ x₂ := by
  have read := (probe_lift R mf hd).mp hx
  rw [probe_lift R' mf hd]
  exact ⟨fun h j hj => (read j hj).symm.trans (h j hj),
    fun h j hj => (read j hj).trans (h j hj)⟩

def Trace (V : ZFCModel.{0}) (L f G A B C u T : V.obj) :=
  ∀ s t n d, V.mem s L → V.mem t L → V.mem n V.omega → V.mem d V.omega →
    (V.atPair T (V.ordered s t) (V.ordered n d) ↔
      ∃ x y v, V.atPair G x y ∧ Truth V A B C x y v ∧ Probe V f d s x ∧
        Probe V f d t y ∧ (V.mem n v ↔ u = V.empty))

theorem make_trace (pair : ProdSet V.toSets L L J)
    (sq : ProdSet V.toSets V.omega V.omega Q) (pr : ProdSet V.toSets J Q K)
    (f G A B C u : V.obj) : ∃ T, V.sub T K ∧ Trace V L f G A B C u T := by
  obtain ⟨T,hT⟩ := V.relate J Q (push G (push A (push B (push C
    (push f (push u (push V.empty (V.env V.omega))))))))
    (fun z => ∃ s t n d x y v, z 0 = V.ordered s t ∧ z 1 = V.ordered n d ∧ V.atPair (z 2) x y ∧
      (V.sub v (z 9) ∧ ∀ i, V.mem i (z 9) →
        (V.mem i v ↔ ¬ (Below V (z 3) i x ∨ Below V (z 4) i y ∨ Seen V (z 5) i v))) ∧
      Probe V (z 6) d s x ∧ Probe V (z 6) d t y ∧ (V.mem n v ↔ z 7 = z 8))
    (by unfold Below Recursive.Seen Probe; sets16410)
  refine ⟨T,fun _ h => (pr _).mpr (hT.1 _ h),?_⟩
  intro s t n d ms mt mn md
  rw [rel_all hT]
  constructor
  · rintro ⟨_,_,s',t',n',d',x,y,v,e,h,H⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
    exact ⟨x,y,v,H⟩
  rintro ⟨x,y,v,H⟩
  exact ⟨(prod_mem pair).mpr ⟨ms,mt⟩,(prod_mem sq).mpr ⟨mn,md⟩,s,t,n,d,x,y,v,rfl,rfl,H⟩

end
end IU11121.Spectra.FreshRows
