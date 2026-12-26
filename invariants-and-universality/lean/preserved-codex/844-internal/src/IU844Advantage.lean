import IU844Weights
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n r m : Num A} {b R Y U V W p a s y t x z f : M}
set_option maxHeartbeats 27000000
set_option maxRecDepth 7600

noncomputable def denominator (n : Num A) : Num A := pow2 (n+1+1)

def Losing (U y V : M) : Prop := ∀ t, t ∈ᵐ V ↔ t ∈ᵐ U ∧ MissToken y t

theorem Size.losing (h : Size U k) (y : M) :
    ∃ V, Losing U y V ∧ ∃ j : Num A, Size V j := by
  have d : Internal₁ (MissToken y) := fun ht => FO.missToken (FO.const y) ht
  exact h.restrict d

theorem Size.missWords (h : Size W i) (f y : M) :
    ∃ X, MissWords W f y X ∧ ∃ j : Num A, Size X j := by
  let R := fun s => ∃ V, App f s V ∧ ¬ y ∈ᵐ V
  have dr : Internal₁ R := by
    intro α s hs
    unfold R
    inside
  exact h.restrict dr

theorem Tokens.challenge (u : Tokens R i.val p U) (sw : Size W (pow2 m))
    (fw : FuncSpace m.val b W) (emb : Injection W U)
    (no : ¬ MatrixOffer A.w b n.val Y R) :
    ∃ y V, y ∈ᵐ Y ∧ Losing U y V ∧
      ∀ j : Num A, Size V j → pow2 m ≤ denominator n * j := by
  obtain ⟨f,mf,inj⟩ := emb
  obtain ⟨g,mg,proj⟩ := u.projection A.zf mf
  by_contra bad
  apply no
  refine ⟨_,_,_,_,_,_,g,Num.succ n,Num.succ (n+1),(denominator n).mem,pow2_exp _,
    m.mem,fw,(pow2 m).mem,Equip.inverse sw A.zf,mg,?_⟩
  intro y yy
  obtain ⟨X,hx,j,sx⟩ := sw.missWords g y
  refine ⟨X,j.val,(denominator n*j).val,hx,j.mem,Equip.inverse sx A.zf,Num.mul _ _,?_⟩
  change denominator n*j < pow2 m
  apply lt_of_not_ge
  intro le
  obtain ⟨V,hv⟩ := A.zf.sep (MissToken y) U (by apply FO.missToken <;> inside)
  refine bad ⟨y,V,yy,hv,?_⟩
  intro l sl
  refine le.trans (mul_le_mul_of_nonneg_left (sx.le sl ?_) (Num.nonneg _))
  have xw : Sub X W := fun x h => ((hx x).1 h).1
  obtain ⟨h,gh,eq⟩ := A.zf.restrict mf.1 xw
  refine ⟨h,⟨gh,?_⟩,?_⟩
  · intro x t xx ht
    have ft := (eq x xx t).1 ht
    obtain ⟨xw',a,ga,ya⟩ := (hx x).1 xx
    exact (hv t).2 ⟨mf.2 x t xw' ft,a,proj x t a ft ga,ya⟩
  · exact fun x y t xt yt => inj x y t ((eq x (gh.domain xt) t).1 xt)
      ((eq y (gh.domain yt) t).1 yt)

theorem Tokens.advantage (u : Tokens R i.val p U) (su : Size U k) (tb : Two b)
    (ne : InhabitedSet R) (no : ¬ MatrixOffer A.w b n.val Y R) :
    ∃ y V, y ∈ᵐ Y ∧ Losing U y V ∧ ∃ j : Num A, Size V j ∧
      k ≤ (denominator n + denominator n) * j := by
  obtain ⟨m,lo,hi⟩ := Num.lowerPower k (su.nonempty.mpr (u.ne A.zf ne))
  obtain ⟨W,fw⟩ := A.zf.mapsSpace m.val b
  have sw := Size.words m tb fw
  obtain ⟨y,V,yy,hv,lim⟩ := u.challenge sw fw (sw.embeds su lo) no
  obtain ⟨j,sj⟩ := su.subset (Y := V) (fun t h => ((hv t).1 h).1)
  have d := lim j sj
  refine ⟨y,V,yy,hv,j,sj,hi.le.trans ?_⟩
  rw [add_mul]
  exact add_le_add d d

end IU844
