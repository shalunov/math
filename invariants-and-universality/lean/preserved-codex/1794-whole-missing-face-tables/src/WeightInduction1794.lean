import HeightStep1794

/-! The last-face proposal itself is an old coordinate. Fix it, pull the remaining proposals back to the previous faces, and apply the induction hypothesis. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

open IU1632
variable {I : Type (u+1)} {X : I → Type (u+1)} {s₀ : Spaces.{u}}
variable {l₀ : Coordinates X}

theorem Ground.pull_labels (d : Ground V) (ha : a ∈ V) (hm : M ∈ V)
    (fn : SetFunction S M F) (f : Obj.{u} → Obj.{u})
    (ext : ∀ x y : Obj.{u}, x.Equiv y → (f x).Equiv (f y))
    (sub : ∀ x ∈ a, f x ∈ S) (fm : Binary V (fun x y => pairSet (f x) y ∈ F)) :
    ∃ G ∈ V, SetFunction a M G ∧ ∀ x ∈ a, ∀ y ∈ M, pairSet x y ∈ G ↔ pairSet (f x) y ∈ F := by
  obtain ⟨G,hg,m,t⟩ := d.relation ha hm _ fm (fun _ _ _ _ u v =>
    (PSet.Mem.congr_left (pairSet_congr (ext _ _ u) v)).mp)
  refine ⟨_,hg,⟨m,fun x hx => ⟨?_,?_⟩⟩,t⟩
  · obtain ⟨_,hy,w⟩ := (fn.2 _ (sub _ hx)).1
    exact ⟨_,hy,(t _ hx _ hy).mpr w⟩
  · exact fun _ hy _ hz a b => (fn.2 _ (sub _ hx)).2 _ hy _ hz ((t _ hx _ hy).mp a)
      ((t _ hx _ hz).mp b)

theorem Ground.raise_weight (d : Ground V) (s : SingularData V K M)
    (cf : ∀ y ∈ M, ¬Cofinal V y K) (ne : ¬a.Equiv b) (ha : a ∈ V) (hb : b ∈ V)
    (x₀ : Tuple X) (hs : l₀.nodes ∈ V) (ht : l₀.ports ∈ V)
    (hy : Y ∈ V) (space : FullFunctions V l₀.nodes M Y)
    (hw : W ∈ V) (w : SetFunction l₀.nodes M W) (u : l₀.noMajorant V M W) :
    ∃ H ∈ V, SetFunction (extendCodes l₀ Y ne).nodes M H ∧
      (extendCodes l₀ Y ne).noMajorant V M H := by
  have hm := d.trans s.ground s.short
  have om := s.ordinal.element s.short
  have cart := extend_cart l₀ Y ne
  obtain ⟨_,hh,fn,m⟩ := d.next_height s cf hs hy space hw w (d.cartesian_in hs hy cart) cart
  refine ⟨_,hh,fn,fun F hf lab => ?_⟩
  have last (x) (h : x ∈ l₀.nodes) : pairSet a x ∈ (extendCodes l₀ Y ne).ports :=
    (extend_ports _ x₀ _ _ _).mpr (.inl ⟨_,h,.refl _⟩)
  obtain ⟨y,yv,fy,ly⟩ := d.pull_labels hs hm lab (pairSet a)
    (fun _ _ e => pairSet_congr (.refl _) e) last (by unfold Binary;ground_formula)
  obtain ⟨r,er⟩ := repr_all Y ((space _ yv).mpr fy)
  have yr := repr_mem r
  have rv := d.trans hy yr
  have earlier (z) (h : z ∈ l₀.ports) : pairSet b (pairSet z (repr r)) ∈
      (extendCodes l₀ Y ne).ports :=
    (extend_ports _ x₀ _ _ _).mpr (.inr ⟨_,h,_,yr,.refl _⟩)
  obtain ⟨_,hg,g,lg⟩ := d.pull_labels ht hm lab (fun z => pairSet b (pairSet z (repr r)))
    (fun _ _ e => pairSet_congr (.refl _) (pairSet_congr e (.refl _))) earlier
    (by unfold Binary;ground_formula)
  obtain ⟨x,v,hv,e,all⟩ := u _ hg g
  have xs := l₀.node.inside x
  obtain ⟨_,hi,t⟩ := (fy.2 _ xs).1
  obtain ⟨_,hj,a',b',q⟩ := m _ xs _ yr _ hv _ hi e ((PSet.Mem.congr_right er).mp t)
  refine ⟨append x r,_,hj,a',?_⟩
  rintro (_|i)
  · exact ⟨_,q,(ly _ xs _ hi).mp t⟩
  · obtain ⟨_,hl,n⟩ := all i
    have lt := b'.elim (fun e' => (om.element hj).trans e' hl)
      (fun e' => (PSet.Mem.congr_right e').mp hl)
    exact ⟨_,lt,(lg _ (l₀.port.inside _) _ (om.trans hv hl)).mp n⟩

end IU1794.Extension.Internal.Ordinary.Total
end
