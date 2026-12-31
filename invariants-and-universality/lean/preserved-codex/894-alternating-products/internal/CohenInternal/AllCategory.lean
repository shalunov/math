import CohenInternal.CategoryPath
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem OnlyC.accepted (v : OnlyC W n) (l : EndsCL W n U) (b : FitsBox (hi e) n T)
    (a : InCyl G (look (hi e) n)) (c : Hits p (graph (join (bank A T n n) G)) e) :
    Accepted U (S n) p e A := by
  obtain ⟨s,h,g⟩ := compile_gates U (S n) p
  obtain ⟨H,u,y⟩ := section_exists h g e
  let F := fun i => OpenCode (look s i) e (bank A T n i)
  have d {Γ : Type u} {C : Ctx M Γ} {I : Γ → N M} (i : Num C I) :
      D C (fun z => F (I z)) :=
    openCodeD ((Num.const _).look i) (Num.const _) (bankD _ _ _ i)
  have p₀ (k) : k ≤ n → F k → F 0 := by
    apply D.ind (r:=fun i => i ≤ n → F i → F 0) _ _ _ k
    · let j := Num.norm (V.root M)
      exact (j.le (Num.const _)).imp ((d j).imp (d (Num.const 0)))
    · exact fun _ t => t
    intro i ih t f
    have r := Sle.mp t
    apply ih (.inr r)
    apply ((l.gates g (.inr (next n)) i r).category (v _ r) _ _).mpr
    exact ⟨_,b i r,by rw [← bank_next A T r];exact f⟩
  have x := p₀ n (refl _) (((g n (next _)).category l.2.1 _ _).mpr
    ⟨G,a,(h _ _).mpr c⟩)
  unfold F at x
  rw [bank_zero] at x
  exact ⟨H,u,(y _ _).mpr x⟩

theorem TableRow.singleton (h : TableRow p) (A V R : Real M) (j w : N M) :
    ∃ t, OpenAt (atTest p A V) (cp (cp j t) w) R := by
  let k := plus (S j) (S w)
  let v := Cyl V k
  let y := Cyl R k
  obtain ⟨m,a⟩ := Finite.mask_of_pred (P:=fun u => u = y)
    (fun u => u.eq (Num.const y)) ⟨S y,fun _ e => e.symm ▸ next y⟩
  let t := cp k (tab (S v) (fun _ => m))
  have l : lo t = k := lo_cp _ _
  have b : look (hi t) v = m := by
    rw [show hi t = _ from hi_cp _ _]
    exact look_tab (kon (o:=Null M) m).1 (next v)
  have c : count (Row t v) = 1 := by
    apply Card.value
    apply Card.one (a:=y)
    intro z
    rw [Row,b,a]
    exact ⟨And.right,fun e => ⟨⟨R,by rw [e,l]⟩,e⟩⟩
  refine ⟨t,(h.at_pair _ _ _ _ _ _).mpr ?_⟩
  rw [l]
  change Affordable t v j w ∧ Mask (look (hi t) v) y
  rw [Affordable,c,l,b,a]
  exact ⟨refl _,rfl⟩

/-- Part 1 for every internal word consisting entirely of category letters,
including the empty earlier tuple. Uses only AD and the stock providers. -/
theorem all_category (ad : AD M) (A : Real M) (v : OnlyC W n) : CatFull A W n := by
  apply byContradiction
  intro f
  obtain ⟨U,l,e,x⟩ := cat_search ad f
  obtain ⟨p,h⟩ := category_table M
  obtain ⟨r,d,c,s,j,y⟩ := x p (h.paid A)
  obtain ⟨w,b⟩ := cat_localize_from ad (v.localizes ad) (Y:=CatEscape A n e r d j)
    (cat_escape_region _ _ _ _ _ _) y
  obtain ⟨T,z,g⟩ := b.witness
  obtain ⟨G,a,⟨V,S₀,q,t,_,_⟩,_⟩ := g.witness
  obtain ⟨u,m⟩ := h.singleton A V S₀ j w
  apply cat_no_table l s b.rect
  refine ⟨u,v.accepted (T:=T) (G:=G) l ?_ ?_ ((c T G V S₀ q t _).mpr m)⟩
  · rwa [hi_cp]
  rwa [hi_cp]

end CohenWords.Internal
