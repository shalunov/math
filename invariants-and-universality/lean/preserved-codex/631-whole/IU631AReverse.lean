import IU631ARecord
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


def record (n : N M) (K W x : M.obj) := snd M
  (read M W (table n K (view M (left M x)) (snd M x)))

theorem recordV (n : N M) (K W : M.obj) : V (base M) (record n K W) :=
  sndDef ((V.const W).rd (tableV n K (RV.view (leftV (V.root M))) (sndDef (V.root M))))

theorem readBack (k : M.Ordinal K) (hz : M.mem M.empty K) {W : M.obj}
    (hw : Witness M n (ProdQ M K) W)
    (cover : ∀ B, full M.mem B K → ∀ γ, M.mem γ K →
      ∃ t q T, InjTuple M n (ProdQ M K) t ∧ app M.mem W t (M.ordered q γ) ∧
        Window n B P T ∧ ∀ i, M.mem i n.v → M.mem (snd M (read M t i)) T) :
    ∃ f, Rule n K P f := by
  obtain ⟨D,d⟩ := argsSet n K P
  have v := recordV n K W
  let F := fun x => if M.mem (record n K W x) K then record n K W x else M.empty
  have vf : V (base M) F := V.ite (v.mem (V.const _)) v (V.const _)
  obtain ⟨f,hf,ef⟩ := graph_exists_on D (B:=fun a => M.mem a K) vf
    (by intro x _; unfold F; split <;> assumption)
  refine ⟨f,?_,?_⟩
  · rwa [show (fun x => M.mem x D) = Args n K P from funext fun _ => propext (d _)] at hf
  intro B hb γ hγ
  obtain ⟨t,q,T,a,b,c,u⟩ := cover B hb γ hγ
  have s : Size n K T := ⟨fun _ h => hb.1 _ (c.1.1 _ h),c.1.2⟩
  obtain ⟨r,hr⟩ := encode k a s u
  have mem := (M.power_spec _ _).mpr r.sub
  have h := ef _ ((d _).mpr ⟨r.v,T,mem,⟨s,c.2⟩,rfl⟩)
  have eq : record n K W (M.ordered r.v T) = γ := by
    rw [record,leftE,sndOp,view_eq,hr,read_spec hw.1 b,sndOp]
  unfold F at h
  rw [eq,ite_eq_left hγ] at h
  exact ⟨r.v,T,mem,c,h⟩

theorem fullCart (Q : M.obj) (h : full M.mem B K) :
    full M.mem (cart M Q B) (cart M Q K) := by
  obtain ⟨g,m,i,_⟩ := Equinumerous.reads h.2
  apply full_image ((leftV (V.root M)).ord ((V.const g).rd (sndDef (V.root M))))
  · intro p hp
    obtain ⟨x,a,rfl,hx,ha⟩ := (cart_spec (M:=M) _ _ _).mp hp
    rw [leftE,sndOp]
    exact (cart_spec _ _ _).mpr ⟨_,_,rfl,hx,m _ ha⟩
  · intro p q hp hq e
    obtain ⟨x,a,rfl,_,ha⟩ := (cart_spec (M:=M) _ _ _).mp hp
    obtain ⟨y,b,rfl,_,hb⟩ := (cart_spec (M:=M) _ _ _).mp hq
    rw [leftE,sndOp,leftE,sndOp] at e
    obtain ⟨rfl,s⟩ := op_inj (M:=M) e
    rw [i _ _ ha hb s]
  · intro p hp
    obtain ⟨x,a,rfl,hx,ha⟩ := (cart_spec (M:=M) _ _ _).mp hp
    exact (cart_spec _ _ _).mpr ⟨_,_,rfl,hx,h.1 _ ha⟩

theorem padTags (e : Embeds M n.v X) (t : M.obj)
    (b : ∀ i, M.mem i n.v → M.mem (snd M (read M t i)) X) :
    ∃ T, Size n X T ∧ ∀ i, M.mem i n.v → M.mem (snd M (read M t i)) T := by
  obtain ⟨g,hg,ge⟩ := graph_exists_on n.v (B:=fun _ => True)
    (sndDef ((V.const t).rd (V.root M))) (fun _ _ => trivial)
  obtain ⟨T,s,r⟩ := pad e g (fun i hi => by rw [read_spec hg (ge i hi)]; exact b _ hi)
  exact ⟨T,s,fun i hi => by rw [← read_spec hg (ge i hi)]; exact r _ hi⟩

theorem qPoint (M : Model.{u}) : ∃ q, M.mem q (quot M) :=
  ⟨_,(mem_quot M _).mpr ⟨view M M.empty,rfl⟩⟩

theorem singleNec (k : M.Ordinal K) (o : M.sub M.omega K)
    (h : ∃ W, Witness M n (ProdQ M K) W) :
    ∃ f, Rule n K (M.pair K K) f := by
  obtain ⟨W,hw⟩ := h
  apply readBack k (o _ M.infinity.1.1) hw
  intro B hb γ hγ
  obtain ⟨q,hq⟩ := qPoint M
  have s := fullCart (quot M) hb
  obtain ⟨t,a,b⟩ := hw.2 _ s _ ((cart_spec (M:=M) _ _ _).mpr ⟨q,γ,rfl,hq,hγ⟩)
  obtain ⟨T,r,u⟩ := padTags (enough n o hb) t (by
    intro i hi
    obtain ⟨x,y,e,_,hy⟩ := (cart_spec (M:=M) _ _ _).mp (Slot.entry a.1 hi).1
    rw [e,sndOp]; exact hy)
  exact ⟨t,q,T,inj_mono a s.1,b,⟨r,K,(M.pair_spec _ _ _).mpr (.inl rfl),
    fun _ p => hb.1 _ (r.1 _ p)⟩,u⟩

end IU631Arbitrary
