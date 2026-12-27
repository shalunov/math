import IU222LabelChart
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {k m n i : N M} {f : Fn M} {P : Real M → Prop}

def TaggedCell (k : N M) (f : Fn M) (i : N M) (P : Real M → Prop) (r : Real M) :=
  label k f r = i ∧ P (residual k r)

theorem taggedCellD (h : Chart k f) (i : N M) (p : Region M P) :
    Region M (TaggedCell k f i P) :=
  fun v => ((labelD h v).eq (Num.const _)).and (p (residualD k v))

theorem taggedCell_card (h : Chart k f) (l : i < pow k) (p : Region M P) (m : N M) :
    Card (slice (TaggedCell k f i P) (plus k m)) (size P m) := by
  let y := fun w => Cyl (install (f i) (unword w)) (plus k m)
  have d : Inside y := graph_exists (cylD (installD (Num.const _)
    (unwordD (Num.norm (V.root _)))) (Num.const _))
  apply (size_card p m).map d
  · intro u v hu hv a
    have b := ((agree_chart h m _ _).mp (cyl_agree a)).2
    rw [(chart_install h l _).2,(chart_install h l _).2] at b
    exact lev_agree (hitLevel hu) (hitLevel hv) b
  intro w
  constructor
  · rintro ⟨r,rfl,e,t⟩
    refine ⟨_,⟨_,rfl,t⟩,cyl_eq ((agree_chart h m _ _).mpr ?_)⟩
    rw [(chart_install h l _).1,(chart_install h l _).2]
    exact ⟨e.symm,rev (agreeCyl (unword_cyl _))⟩
  rintro ⟨_,⟨r,rfl,t⟩,rfl⟩
  refine ⟨install (f i) r,cyl_eq ((agree_chart h m _ _).mpr ?_), (chart_install h l r).1, ?_⟩
  · simp only [(chart_install h l _).1,(chart_install h l _).2,true_and]
    exact rev (agreeCyl (unword_cyl _))
  rwa [(chart_install h l r).2]

def weighted (a n : N M) := iter 0 (fun _ z => plus z a) n

theorem weightedD {a n : Γ → N M} (v : Num A a) (w : Num A n) :
    Num A (fun z => weighted (a z) (n z)) :=
  Num.iter (s:=fun t _ x => plus x (a t)) (Num.const _) w
    ((Num.norm (V.last _)).add v.up.up)
theorem weighted_s (a n : N M) :
    weighted a (S n) = plus (weighted a n) a :=
  iter_succ _ (fun _ v => v.add (Num.const _)) _
theorem weighted_zero (a : N M) : weighted a 0 = 0 :=
  iter_zero _ (fun _ v => v.add (Num.const _))

def Accept (k : N M) (f : Fn M) (n : N M) (P : Real M → Prop) (r : Real M) :=
  label k f r < n ∧ P (residual k r)

/-- Exact joint cylinder counts. This also works for the projections of
arbitrary internal P to words extendible into P. -/
theorem accepted_size (h : Chart k f) (p : Region M P) (m : N M) (l : n ≤ pow k) :
    size (Accept k f n P) (plus k m) = weighted (size P m) n := by
  let W := fun i => slice (Accept k f i P) (plus k m)
  have d : SeqDef M W := by
    intro Γ A i w u v
    apply D.exR
    let r := RV.view (V.last A)
    exact (v.up.eq (cylD r (Num.const _))).and
      (((labelD h r).lt u.up).and (p (residualD k r)))
  apply Card.value
  apply D.ind (r:=fun i => i ≤ pow k → Card (W i) (weighted (size P m) i)) _ _ _ n l
  · let i := Num.norm (V.root M)
    exact (i.le (Num.const _)).imp (cardD (P:=fun t => W (asN M t))
      (d i.up (Num.norm (V.last _))) (weightedD (Num.const _) i))
  · intro _
    rw [weighted_zero]
    exact Card.zero (fun _ ⟨_,_,v,_⟩ => lt0 _ v)
  intro i ih v
  have u := Sle.mp v
  rw [weighted_s]
  apply (ih (.inr u)).add (taggedCell_card h u p m)
  · rintro _ ⟨r,rfl,a,_⟩ ⟨s,e,b,_⟩
    exact ne_of_lt a (((agree_chart h m _ _).mp (cyl_agree e)).1.trans b)
  intro w
  constructor
  · rintro ⟨r,rfl,a,t⟩
    rcases ltS.mp a with e|e
    · exact .inr ⟨r,rfl,e,t⟩
    · exact .inl ⟨r,rfl,e,t⟩
  rintro (⟨r,rfl,a,t⟩|⟨r,rfl,a,t⟩)
  · exact ⟨r,rfl,ltS.mpr (.inr a),t⟩
  · exact ⟨r,rfl,ltS.mpr (.inl a),t⟩

theorem accept_normalizer (h : Chart k f) (l : n ≤ pow k) :
    size (fun r => label k f r < n) k = n := by
  have a := accepted_size h (P:=fun _ => True) (fun _ => ((V.const M.empty).eq (V.const M.empty)).congr (fun _ => iff_of_true rfl trivial)) 0 l
  have e : Accept k f n (fun _ => True) = fun r => label k f r < n := by
    funext r; simp [Accept]
  rw [e,p0,size_all,pow,stretch_zero] at a
  rw [a]
  apply D.ind (r:=fun i => weighted 1 i = i) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (weightedD (Num.const _) i).eq i
  · rw [weighted_zero]
  intro i ih
  rw [weighted_s,ih]
  exact (ps i 0).trans (congrArg S (p0 i))

theorem residual_cylinder (h : Chart k f) (l : i < pow k) {w : N M} (a : Level m w) :
    size (TaggedCell k f i (fun r => Cyl r m = w)) (plus k m) = 1 := by
  unfold size
  rw [(taggedCell_card h l (P:=fun r => Cyl r m = w)
    (fun r => (cylD r (Num.const _)).eq (Num.const _)) m).value]
  apply Card.value
  apply Card.one (a:=w)
  intro v
  refine ⟨fun ⟨_,t,e⟩ => t.trans e,?_⟩
  obtain ⟨r,rfl⟩ := a
  exact fun e => ⟨r,e,rfl⟩

end IU222FO.Decode
