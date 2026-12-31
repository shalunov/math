import CohenInternal.PairTags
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

open Reading Listing.Lottery Listing.Lottery.Shift

variable {F₀ : N M → N M → Prop} {r t h l b₀ : N M}

variable {D₀ D₁ : N M → Prop} {x y : Γ → Real M} {K₀ : Γ → N M}

open Representation (indexed)
variable {L₀ : Series M} {u c₀ a₁ : N M}

variable {g : Grid n w} {s₀ z l₀ : N M}

variable {v : N M}

def rowRate (n j w : N M) := rate (S (plus (S j) (S w))) (accuracy n)

theorem row_beats (ad : AD M) {r d : Op M} (h : TableRow p) (l : CatForward A n e p r)
    (v : Typical (look w n) (CatEscape A n e r d j T)) :
    Beats (catSeries (rowRate n j w)) j w n (CatTicketMiss r (bank A T n n) n w) := by
  let h₀ := rowRate n j w
  let N₀ := pow (requests (accuracy n) h₀)
  let B := bank A T n n
  obtain ⟨k₀,H,f,a⟩ := cat_requests ad v N₀
  refine ⟨plus k₀ (S (plus (S j) (S w))),fun k y => ?_⟩
  let g := canon (fields k) (pow h₀)
  let F := fun s => CatTicketMiss r B n w ((catSeries h₀).args j w k s)
  have m : LocalPred M F := cat_ticket_pred _ _ _ _ ((catSeries h₀).args_in j w k)
  have b : ∀ i, i < N₀ → tag e k B H i < fields k := by
    intro i t
    obtain ⟨_,⟨V,Y,x,u,_⟩,_⟩ := f i t
    rw [tag_eq x u]
    exact field_bound ⟨_,rfl⟩ ⟨_,rfl⟩
  have inj : ∀ i j, i < N₀ → j < N₀ → tag e k B H i = tag e k B H j → i = j := by
    apply all_distinct
    intro i j t o q
    obtain ⟨_,⟨V,Y,x,u,_⟩,_⟩ := f i (IU823FO.trans t o)
    obtain ⟨_,⟨V',Y',x',u',_⟩,_⟩ := f j o
    rw [tag_eq x u,tag_eq x' u'] at q
    exact a i j t o k (ll (leP _ _) y) V Y V' Y' x u x' u' (cp_inj q)
  apply paid_trials (g:=g) (tag_in e k B H) m b inj
  intro i t
  obtain ⟨c,⟨V,Y,x,u,_⟩,_⟩ := f i t
  rw [tag_eq x u]
  apply row_lottery (j:=j) (u:=w) (ll (leQ _ _) y) m _ rfl
  intro s q z
  apply q
  refine ⟨_,c,(l T _ V Y x u _).mpr ?_⟩
  apply (h.at_pair _ _ _ _ _ _).mpr
  rw [(catSeries_spec h₀ k s).1]
  exact z

/-- Part 1 for every internal finite word, in its original order. -/
theorem category_word (ad : AD M) (den : Density M) (A W : Real M) (n : N M) :
    CatFull A W n := by
  apply byContradiction;intro f
  obtain ⟨e,p,r,d,j,w,h,l,u⟩ := category_adversary ad den f
  obtain ⟨T,v,z⟩ := u (catSeries (rowRate n j w))
  exact z (row_beats ad h l v)

end CohenWords.Internal
