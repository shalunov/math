import IU221Compact
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


variable {P Q : N M → N M → Prop} {B : N M → Prop} {m n b k : N M}

def Injection (P Q : N M → Prop) (t : Fn M) :=
  (∀ x, P x → Q (t x)) ∧ ∀ x y, P x → P y → t x = t y → x = y

theorem uniform (ad : AD M) (d : LocalPred M B) (p : SeqDef M P) (q : SeqDef M Q)
    (h : ∀ u, B u → Embeds (P u) (Q u)) :
    ∃ g : M.obj, ∀ u, B u → Injection (P u) (Q u) (IU821FO.row M g u) := by
  apply choice_sequence (P:=fun u t => B u → Injection (P u) (Q u) t) ad
  · intro Γ A i t a r
    apply D.imp (d a)
    let x := Num.norm (V.last A)
    let y := Num.norm (V.last A.up)
    exact D.and (D.allN ((p a.up x).imp (q a.up (r.up.call x))))
      (D.allN (D.allN ((p a.up.up x.up).imp ((p a.up.up y).imp
      (((r.up.up.call x.up).eq (r.up.up.call y)).imp (x.up.eq y))))))
  intro u
  by_cases v : B u
  · obtain ⟨e,g⟩ := h u v
    exact ⟨_,fnVal M e,fun _ => g⟩
  exact ⟨_,inside_const 0,fun t => (v t).elim⟩

theorem copiesD (p : LocalPred M B) (n : N M) : LocalPred M (fun u => Copies B n u) :=
  fun b => Dcopies (P:=fun _ => B) (p (Num.norm (V.last _))) (Num.const n) b

theorem fibresD (d : SeqDef M P) (n : N M) :
    SeqDef M (fun i => Copies (P i) n) := by
  intro Γ A i j a u
  exact Dcopies (P:=fun t => P (i t)) (d a.up (Num.norm (V.last _))) (Num.const n) u

theorem unpack {t : N M} (h : Copies B n t) :
    t = cp (lo t) (hi t) ∧ B (lo t) ∧ Level n (hi t) := by
  obtain ⟨w,v,rfl,p,q⟩ := h
  simp only [lo_cp,hi_cp]
  exact ⟨trivial,p,q⟩

def transport (g h : M.obj) (L R : N M → N M → N M) (t : N M) :=
  let u := lo (lo t)
  let j := IU821FO.row M g u (hi (lo t))
  let z := L u (lo j)
  cp (cp z (IU821FO.row M h z (cp (R u (lo j)) (hi t)))) (hi j)

theorem transport_in (g h : M.obj) {L R : N M → N M → N M} (l : Step L) (r : Step R) :
    Inside (transport g h L R) := by
  apply graph_exists
  let a := Num.norm (V.root M)
  let i := (rowD (V.const g) a.lo.lo).call a.lo.hi
  let z := l a.lo.lo i.lo
  exact (z.cp ((rowD (V.const h) z).call ((r a.lo.lo i.lo).cp a.hi))).cp i.hi

/-- Count a relation between two finite word levels by the two projections.
The witnesses realizing each comparison are chosen inside the model. -/
theorem double_count (ad : AD M) (d : LocalPred M B) (c : Card B m)
    (p : SeqDef M P) (q : SeqDef M Q)
    (lower : ∀ u, B u → Embeds (Level n) (Copies (P u) b))
    (upper : ∀ z, Level n z → Embeds (Copies (Q z) k) (Level n))
    {L R : N M → N M → N M} (l : Step L) (r : Step R)
    (ok : ∀ u x, B u → P u x → Level n (L u x) ∧ Q (L u x) (R u x))
    (inj : ∀ u x v y, B u → P u x → B v → P v y →
      L u x = L v y → R u x = R v y → u = v ∧ x = y) :
    stretch m k ≤ stretch (pow n) b := by
  have lev : LocalPred M (Level n) := fun a => levelD (Num.const _) a
  obtain ⟨g,hg⟩ := uniform ad d (P:=fun _ => Level n) (fun _ i => lev i) (fibresD p b) lower
  obtain ⟨h,hh⟩ := uniform ad lev (Q:=fun _ => Level n) (fibresD q k) (fun _ i => lev i) upper
  let dst := copy_count (copiesD lev n) (copy_count lev (level_count _) n) b
  let src := copy_count (copiesD d n) (copy_count d c n) k
  have e : stretch (stretch m n) k ≤ stretch (stretch (pow n) n) b := by
    apply src.le dst (transport_in g h l r)
    · rintro _ ⟨_,a,rfl,⟨u,x,rfl,bu,tx⟩,ta⟩
      let j := IU821FO.row M g u x
      have z := unpack ((hg u bu).1 x tx)
      have pair := ok u (lo j) bu z.2.1
      simp only [transport,lo_cp,hi_cp]
      exact ⟨_,_,rfl,⟨_,_,rfl,pair.1,(hh _ pair.1).1 _ ⟨_,_,rfl,pair.2,ta⟩⟩,z.2.2⟩
    · rintro _ _ ⟨_,a,rfl,⟨u,x,rfl,bu,tx⟩,ta⟩ ⟨_,b',rfl,⟨v,y,rfl,bv,ty⟩,tb⟩ eq
      let i := IU821FO.row M g u x
      let j := IU821FO.row M g v y
      have h₁ := unpack ((hg u bu).1 x tx)
      have h₂ := unpack ((hg v bv).1 y ty)
      have a₁ := ok u (lo i) bu h₁.2.1
      have a₂ := ok v (lo j) bv h₂.2.1
      simp only [transport,lo_cp,hi_cp] at eq
      obtain ⟨eq₁,same⟩ := cp_inj eq
      obtain ⟨left,right⟩ := cp_inj eq₁
      have he : L u (lo i) = L v (lo j) := left
      change IU821FO.row M h (L u (lo i)) (cp (R u (lo i)) a) =
             IU821FO.row M h (L v (lo j)) (cp (R v (lo j)) b') at right
      rw [he] at right
      have ha := a₁.2
      rw [he] at ha
      obtain ⟨r',ab⟩ := cp_inj ((hh _ a₂.1).2 _ _ ⟨_,_,rfl,ha,ta⟩ ⟨_,_,rfl,a₂.2,tb⟩ right)
      obtain ⟨uv,ij⟩ := inj u _ v _ bu h₁.2.1 bv h₂.2.1 he r'
      have eqj : IU821FO.row M g u x = IU821FO.row M g v y :=
        h₁.1.trans ((congrArg (fun u => cp u (hi i)) ij).trans
          ((congrArg (cp (lo j)) same).trans h₂.1.symm))
      subst v
      rw [(hg u bu).2 _ _ tx ty eqj,ab]
  rw [stretch_swap m,stretch_swap (pow n)] at e
  exact cancel_stretch e

end IU221FO
