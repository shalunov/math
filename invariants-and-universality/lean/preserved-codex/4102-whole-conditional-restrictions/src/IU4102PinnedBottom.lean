import IU4102GluedClean

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU311Internal IU4101RawPayload
open IU4101BottomBoard IU4101ZeroPrefix Classical
noncomputable section
namespace IU4102.Native
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instRosterMem
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {X Y B T x y f g p q z₀ d v j k i a w I z o e N₀ h c₀ c₁ p₀ p₁ e₀ e₁ q₀ q₁ V₀ V₁ : M.obj}

def PinnedBottom (z₀ k c₀ c₁ P V₀ V₁ D : M.obj) : Prop :=
  ∀ s X Y, IU4102.val V₀ s X → IU4102.val V₁ s Y → CleanPair z₀ k c₀ c₁ P X Y →
  ∀ l b n, M.mem l M.omega → M.mem b M.omega → M.mem n M.omega →
  ∃ r X' Y', SameWord s r l ∧ IU4102.row D n r ∧ IU4102.val V₀ r X' ∧ IU4102.val V₁ r Y' ∧
    (∀ m x, M.mem m b → (IU4102.rel X z₀ m x ↔ IU4102.rel X' z₀ m x)) ∧
    (∀ m x, M.mem m b → (IU4102.rel Y z₀ m x ↔ IU4102.rel Y' z₀ m x))

theorem BottomLine.pinned (H : IU4102.ZF M.obj) {b c : M.obj}
    (gb : RealRoster M.omega B) (gt : RealRoster M.omega T)
    (bx : BottomLine z₀ f X B) (ty : BottomLine z₀ f Y T)
    (gf : IU4103.maps f M.omega M.omega) (bw : M.sub b M.omega)
    (bound : ∀ m l, M.mem m b → IU4102.val f m l → M.mem l c)
    (eq : ∀ l, M.mem l c → read M (rosterArray T) l = read M (rosterArray B) l) :
    ∀ m x, M.mem m b → (IU4102.rel X z₀ m x ↔ IU4102.rel Y z₀ m x) := by
  intro m x mb
  obtain ⟨l,ml⟩ := IU4103.total gf (bw _ mb)
  have lw := (IU4103.typed gf ml).2
  have same := rosterArray_inj H gt gb l l lw lw (eq l (bound _ _ mb ml))
  rw [← bx _ _ _ ml,← ty _ _ _ ml]
  have lb := legal_read_old gb lw
  have lt := legal_read_old gt lw
  rw [same] at lt
  exact ⟨fun lx => IU4103.unique gb lb lx ▸ lt,fun lx => IU4103.unique gt lt lx ▸ lb⟩

variable {G P D : M.obj}
theorem OpenTypedChart.pins (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega) (ha : IU4102.ord a)
    (num : PairNumbering M.omega I z o) (bank : ColumnBank M.omega a I z o e N₀)
    (raw : PhysicalChart M.omega a I z o N₀ X h)
    (ka : M.mem k a) (ki : IU4102.succ k i) (ij : IU4102.succ i j)
    (zz : IU4102.void z₀) (za : M.mem z₀ a)
    (lay : BottomLayout M.omega k c₀ c₁ f g)
    (full : OpenTypedChart M.omega a I z o N₀ X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ V₀ V₁)
    (td : RealTests M.omega D) :
    ∃ G, Tests M M.omega M.empty G ∧ ∀ P, RawGoodSections M M.omega G P →
      PinnedBottom z₀ k c₀ c₁ P V₀ V₁ D := by
  obtain ⟨p,chart⟩ := full.glued H ha ka zz za lay raw
  obtain ⟨q,map,link⟩ := chart.asBoard H hw ha num bank raw ka ki ij zz za lay full
  obtain ⟨G,tg,use'⟩ := map.sections td
  refine ⟨G,tg,?_⟩
  intro P good s Y Z sy sz clean l b n lw bw nw
  obtain ⟨a₀,aw,fwd⟩ := forwardBound H hw lay.left bw
  obtain ⟨a₁,aw',fwd'⟩ := forwardBound H hw lay.right bw
  obtain ⟨c,cw,ac,ac'⟩ := IU4102.Native.jointLength H hw aw aw'
  let d : N M := ⟨c,cw⟩
  obtain ⟨B,sb⟩ := IU4103.total chart.fn (IU4103.typed full.graphs.1 sy).1
  have gb := (IU4103.typed chart.fn sb).2
  obtain ⟨by',bz⟩ := chart.lines _ _ _ _ sy sz sb
  obtain ⟨inj,pool⟩ := clean.glued H lay ((raw.space _).mp (IU4103.typed full.graphs.1 sy).2)
    ((raw.space _).mp (IU4103.typed full.graphs.2 sz).2) gb by' bz
  obtain ⟨x,on,get⟩ := map_exists c ((V.const (rosterArray B)).rd (V.root M))
  have ax : ArrayOn M c x := ⟨on,fun m mc => (get m mc).symm ▸
    (rosterArray_spec B).1.2 m (bounded_nat d m mc)⟩
  obtain ⟨r,y,ry,sr,old,pass⟩ := use' P good c x (small_nat d) (bounded_nat d) ax
    (fun m mc => (get m mc).symm ▸ pool m (bounded_nat d m mc))
    (fun m t mc tc eq => inj m t (bounded_nat d m mc) (bounded_nat d t tc)
      ((get m mc).symm.trans (eq.trans (get t tc))))
    s _ (link _ _ sb) (fun m mc => (get m mc).symm) ⟨l,lw⟩ ⟨n,nw⟩
  have gr := (IU4103.typed map.fn ry).1
  obtain ⟨Y',ry'⟩ := IU4103.total full.graphs.1 gr
  obtain ⟨Z',rz'⟩ := IU4103.total full.graphs.2 gr
  obtain ⟨T,rt⟩ := IU4103.total chart.fn gr
  have gt := (IU4103.typed chart.fn rt).2
  obtain ⟨ty,tz⟩ := chart.lines _ _ _ _ ry' rz' rt
  have eq (m : M.obj) (mc : M.mem m c) :
      read M (rosterArray T) m = read M (rosterArray B) m := by
    rw [IU4103.unique map.fn (link _ _ rt) ry,old _ mc,get _ mc]
  have sub : M.sub b M.omega := bounded_nat ⟨b,bw⟩
  exact ⟨r,Y',Z',sr,pass,ry',rz',
    BottomLine.pinned H gb gt by' ty lay.left sub (fun m u mb mu => ac _ (fwd m u mb mu)) eq,
    BottomLine.pinned H gb gt bz tz lay.right sub (fun m u mb mu => ac' _ (fwd' m u mb mu)) eq⟩

#print axioms BottomLine.pinned
#print axioms OpenTypedChart.pins
end IU4102.Native
