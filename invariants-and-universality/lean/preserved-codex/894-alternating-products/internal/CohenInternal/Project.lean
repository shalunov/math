import CohenInternal.Cylinders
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

open Representation (indexed indexedD compile_op)

def universalOp (M : Model.{u}) : Op M where
  live j := (indexed (lo (lo j))).live (cp (hi (lo j)) (hi j))
  need j := lo (hi (hi j))
  test := indexed_live M
  asks := ident.right.right.left

theorem universalOp_iff (e i : N M) (X : Real M) :
    Hits (universalOp M) X (cp e i) ↔ Hits (indexed e) X i := by
  simp only [Hits,Fires,universalOp,lo_cp,hi_cp,indexed]

def AcceptedC (p : Op M) (i u : N M) (X : Real M) :=
  ∃ v, lo u ≤ lo v ∧ Child p i u (lo v) (hi v) X

def AcceptedL (p : Op M) (i u : N M) (X : Real M) :=
  ∃ v, lo u ≤ lo v ∧ pow (lo v) < stretch (hi v) (S (lo u)) ∧
    hi v ≤ tally (fun w => Child p i u (lo v) w X) (S (lastWord (lo v)))

theorem projectC (p : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b) :
    Test (fun i => AcceptedC p (a i) (b i)) := by
  apply Test.ex (F:=fun i v X => lo (b i) ≤ lo v ∧ Child p (a i) (b i) (lo v) (hi v) X)
  exact (test_check (Check.le (g.ap ident.left).left ident.right.left)).both
    (child_test p (f.ap ident.left) (g.ap ident.left) ident.right.left ident.right.right)

theorem projectL (p : Op M) (f : Computes (Null M) a) (g : Computes (Null M) b) :
    Test (fun i => AcceptedL p (a i) (b i)) := by
  apply Test.ex (F:=fun i v X => lo (b i) ≤ lo v ∧
    pow (lo v) < stretch (hi v) (S (lo (b i))) ∧
    hi v ≤ tally (fun w => Child p (a i) (b i) (lo v) w X) (S (lastWord (lo v))))
  apply Test.both (test_check (Check.le (g.ap ident.left).left ident.right.left))
  apply Test.both (test_check (Check.lt (shiftPC (kon 1) ident.right.left)
    (shiftPC ident.right.right (g.ap ident.left).left.succ)))
  apply Test.vote (F:=fun z w => Child p (a (lo z)) (b (lo z)) (lo (hi z)) w)
    _ (lastWordPC ident.right.left).succ ident.right.right
  exact child_test p (f.ap ident.left.left) (g.ap ident.left.left) ident.left.right.left ident.right

theorem child_sound (h : Child p i w n e (graph B)) (l : lo w ≤ n) (r : InCyl R e) :
    InCyl R w ∧ Hits p (graph (join B R)) i := by
  obtain ⟨⟨x,rfl⟩,y,z⟩ := h
  obtain ⟨t,u⟩ := (detect_iff _ _ _ _).mp z
  have v := (sample_mem _).same r
  rw [Cyl,lo_tab] at v
  exact ⟨y.transfer (v.mono l),(cert_spec _ _ _ _).mpr ⟨_,_,u,r⟩⟩

theorem child_complete (p : Op M) (i : N M) (y : InCyl R w)
    (h : Hits p (graph (join B R)) i) :
    ∃ d, lo w ≤ d ∧ ∀ m, d ≤ m → Child p i w m (Cyl R m) (graph B) := by
  obtain ⟨t,u,v⟩ := h
  obtain ⟨n,g⟩ := bound_graph (p.need (cp i t))
  refine ⟨plus (lo w) n,leP _ _,fun m l => ⟨⟨_,rfl⟩,
    y.transfer ((agreeCyl (sample_mem _)).mono (ll (leP _ _) l)),?_⟩⟩
  apply (detect_iff _ _ _ _).mpr
  refine ⟨t,u,fun j a => ?_⟩
  have k : lo (look (p.need (cp i t)) j) < lo (Cyl R m) := by
    rw [Cyl,lo_tab]
    exact tll (g j a) (ll (leQ _ _) l)
  exact ⟨k,(join_agree B (own R m) _ k).symm.trans ((graph_spec _ _).mp (v j a))⟩

theorem acceptedC_iff (p : Op M) (i u : N M) (B : Real M) :
    AcceptedC p i u (graph B) ↔ ∃ R, InCyl R u ∧ Hits p (graph (join B R)) i := by
  constructor
  · rintro ⟨v,l,h⟩
    exact ⟨_,child_sound h l (sample_mem _)⟩
  rintro ⟨r,v,h⟩
  obtain ⟨d,l,a⟩ := child_complete _ _ v h
  exact ⟨cp d (Cyl r d),by simpa only [lo_cp,hi_cp] using And.intro l (a d (refl d))⟩

end CohenWords.Internal
