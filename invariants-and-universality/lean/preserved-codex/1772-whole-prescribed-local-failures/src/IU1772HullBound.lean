import IU1772HullWitness
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
open IUActualGroundForcing ZFSet Thin Spines
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}


def Contains (U : ZFSet.{u}) (p : List ZFSet.{u}) := ∀ x ∈ p, x ∈ U

theorem gather {args : List ZFSet.{u}} (r : ∀ x ∈ args, Reaches M N L x)
    (u : Level M N L U) : ∃ V, Level M N L V ∧ U ⊆ V ∧ Contains V args := by
  induction args generalizing U with
  | nil => exact ⟨_,u,fun _ k => k,fun _ h => (List.not_mem_nil h).elim⟩
  | cons a p ih =>
    obtain ⟨V,v,s,m⟩ := r a (List.mem_cons_self ..) U u
    obtain ⟨X,x,l,p⟩ := ih (fun _ h => r _ (List.mem_cons_of_mem _ h)) v
    refine ⟨X,x,fun _ h => l (s h),?_⟩
    intro z k
    rcases List.mem_cons.mp k with rfl|b
    · exact l m
    exact p _ b

theorem reaches_base (W : Space N) (sub : M ⊆ N) (up : PowerStep M N)
    (m : L ∈ M) : Reaches M N L L :=
  fun _ l => subset_level W up (sub m) l.1 l

theorem reaches_short (W : Space N) (up : PowerStep M N) (sub : M ⊆ N)
    (W₀ : Space M) (hn : n ∈ M) (xm : X ∈ M) (r : Reaches M N L X) :
    Reaches M N L (Short M n X) :=
  Reaches.power W up r (sub (short_mem W₀ hn xm)) (fun _ h => (short_iff.mp h).1)

theorem reaches_order (W : Space N) (up : PowerStep M N) (sub : M ⊆ N)
    (r : Reaches M N L P.carrier) : Reaches M N L P.orderCode :=
  Reaches.subset W up (Reaches.product W up r r) (sub P.order_mem) P.order_sub

theorem reaches_entries (W : Space N) (up : PowerStep M N) (sub : M ⊆ N)
    (W₀ : Space M) (o : OrdinalSet L) (lm : L ∈ M) (h : t ∈ L) (l : e ∈ L) :
    Reaches M N L (entries e t) := by
  have m := W₀.down lm h
  have s : insert t t ⊆ L := by
    intro a k
    exact (mem_insert_iff.mp k).elim (fun e => e.symm ▸ h) (fun w => o.1 _ h _ w)
  have r := Reaches.subset W up (reaches_base W sub up lm) (sub (insert_mem W₀ m m)) s
  exact Reaches.product W up (at_base l) (Reaches.product W up r (at_base h))

theorem reaches_book (W : Space N) (up : PowerStep M N) (sub : M ⊆ N)
    (W₀ : Space M) (o : OrdinalSet L) (lm : L ∈ M) (h : t ∈ L) (l : e ∈ L)
    (hn : n ∈ M) (_hc : C ∈ M) (r : Reaches M N L C) (k : K ∈ books M (raw M C n t e) t) :
    Reaches M N L K := by
  have en := W₀.prod (W₀.down lm l) (letters_mem W₀ (W₀.down lm h))
  have q := reaches_short W up sub W₀ hn en (reaches_entries W up sub W₀ o lm h l)
  have p := Reaches.product W up r q
  obtain ⟨b,m,_⟩ := books_iff.mp k
  exact Reaches.subset W up
    (Reaches.product W up (Reaches.product W up (at_base h) (at_base h)) p) (sub m) b

end MixedBV.Ground.Relative.Native.Signed.Fusion.Hulls
end
