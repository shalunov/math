import IU11121RowsEquiprobable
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


theorem cylinders_intersect (alg : Algebra V j x b)
    (ha : ProductSpace.Basic V j x a) (he : ProductSpace.Basic V j x e)
    (cap : Intersection V.toSets a e t) : ProductSpace.Basic V j x t ∨ t = V.empty := by
  by_cases some : ∃ r, V.mem r t
  case neg => exact .inr (empty_bound (V := V) fun r m => (some ⟨r,m⟩).elim)
  obtain ⟨r,mr⟩ := some
  obtain ⟨ma,me⟩ := (cap _).mp mr
  obtain ⟨u,f,fu,mf,cf⟩ := ha
  obtain ⟨v,g,fv,mg,cg⟩ := he
  obtain ⟨w,un⟩ := union_set V u v
  have fw : FiniteSubset V.toSets w j := ⟨fun z m => ((un _).mp m).elim (fu.1 z) (fv.1 z),
    finite_union (V := V) fu.2 fv.2 un⟩
  obtain ⟨mx,rf⟩ := (cf _).mp ma
  have rg := ((cg _).mp me).2
  obtain ⟨h,mh,rh⟩ := restrict_map ((alg.1 _).mp mx) fw.1
  refine .inl ⟨_,_,fw,mh,?_⟩
  intro z
  rw [cap,cf,cg]
  constructor
  · rintro ⟨⟨xz,zf⟩,_,zg⟩
    refine ⟨xz,fun i mi => ?_⟩
    rw [rh _ mi]
    rcases (un _).mp mi with hit|hit
    · exact (zf i hit).trans (rf i hit).symm
    exact (zg i hit).trans (rg i hit).symm
  rintro ⟨xz,zh⟩
  have zr (i) (mi : V.mem i w) := (zh i mi).trans (rh i mi)
  exact ⟨⟨xz,fun i m => (zr i ((un _).mpr (.inl m))).trans (rf i m)⟩,
    xz,fun i m => (zr i ((un _).mpr (.inr m))).trans (rg i m)⟩

theorem fair_measure_unique (px : FairProduct V.toSets k j x b μ)
    (py : FairProduct V.toSets k j x b ν) : μ = ν := by
  have alg : Algebra V j x b := ⟨px.2.1,px.2.2.1⟩
  have p := px.2.2.2.1
  have q := py.2.2.2.1
  obtain ⟨d,dyn,hd⟩ := agreement_family p q
  obtain ⟨s,hs⟩ := V.cut b (push j (push x (push V.omega (push V.two (V.env V.empty)))))
    (fun z => Raw V (z 1) (z 2) (z 3) (z 4) (z 0) ∨ z 0 = z 5)
    (by unfold Raw;sets16410)
  have gen : Generated V.toSets x b (fun e => ProductSpace.Basic V j x e ∨ e = V.empty) := by
    refine ⟨p.1,fun _ h => h.elim (alg.2.2.1 _) (fun eq => eq.symm ▸ sigma_empty p.1),?_⟩
    exact fun c sig inc => alg.2.2.2 c sig fun _ m => inc _ (.inl m)
  have read (e) : V.mem e s ↔ ProductSpace.Basic V j x e ∨ e = V.empty := by
    refine (hs _).trans ?_
    change V.mem e b ∧ (Raw V j x V.omega V.two e ∨ e = V.empty) ↔ _
    rw [raw_iff alg.1]
    exact ⟨And.right,fun h => ⟨gen.2.1 _ h,h⟩⟩
  have pair : PairClosed V s s s := by
    intro a e t ma me cap
    apply (read _).mpr
    rcases (read _).mp ma with ha|rfl
    · rcases (read _).mp me with he|rfl
      · exact cylinders_intersect alg ha he cap
      exact .inr (empty_bound (V := V) fun _ m => ((cap _).mp m).2)
    exact .inr (empty_bound (V := V) fun _ m => ((cap _).mp m).1)
  have sd : V.sub s d := by
    intro e m
    refine (hd _).mpr ⟨((hs _).mp m).1,?_⟩
    rcases (read _).mp m with ⟨_,_,fin,ma,h⟩|rfl
    · exact cylinder_agree px py fin ma h
    exact p.2.2.2.1.trans q.2.2.2.1.symm
  obtain ⟨A,mA⟩ := p.2.1
  obtain ⟨B,mB⟩ := q.2.1
  obtain ⟨C,un⟩ := union_set V A B
  exact V.map_ext (codomain mA (show V.sub A C from fun _ m => (un _).mpr (.inl m)))
    (codomain mB (fun _ m => (un _).mpr (.inr m)))
    (fun e me => ((hd _).mp (dynkin_generated gen read pair dyn sd e me)).2)

theorem fair_unique (px : FairProduct V.toSets k j x b μ)
    (py : FairProduct V.toSets k i y c ν) : j = i ∧ x = y ∧ b = c ∧ μ = ν := by
  have eq := box_unique (V := V) px.1 py.1
  subst i
  have eq := V.laws.ext x y fun r => (px.2.1 r).trans (py.2.1 r).symm
  subst y
  have a := px.2.2.1
  have z := py.2.2.1
  have eq := sub_eq (V := V) (a.2.2 c z.1 z.2.1) (z.2.2 b a.1 a.2.1)
  subst c
  exact ⟨rfl,rfl,rfl,fair_measure_unique px py⟩

end
end IU11121.Spectra.FreshRows
