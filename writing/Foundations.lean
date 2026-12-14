import Ethica

/- What Does It Take to Believe in Spinoza’s God?  •  Preprint 1.4
   Run lake env lean writing/Foundations.lean after lake build.
   Each entry prints the complete statement, including its hypotheses.
   The axiom audit for these declarations is part of tools/replicate.py. -/

-- §1 | The background
#check @Ethica.Proofs.I.groundCost

-- §2 | Sharing an attribute
#check @Ethica.Proofs.I.substanceSharingCost
#check @Ethica.Proofs.I.AttributeCuts.split
#check @Ethica.Proofs.I.Models.withoutPairwise
#check @Ethica.Proofs.I.monismCost
#check @Ethica.Proofs.I.GroundAudit.independent

-- §3 | Existence, production, dated consequence and observation
#check @Ethica.Proofs.I.ExistenceAudit.atBearer
#check @Ethica.Proofs.I.ExistenceAudit.empty
#check @Ethica.Proofs.I.ExistenceAudit.source
#check @Ethica.Proofs.I.ProductionAudit.sourceIff
#check @Ethica.Proofs.I.coverageIff
#check @Ethica.Proofs.I.TextualLimits.transmission
#check @Ethica.Proofs.I.TextualLimits.varying
#check @Ethica.Proofs.I.p35
#check @Ethica.Proofs.I.ConceptionTests.Live.reached
#check @Ethica.Proofs.I.ConceptionTests.noEnactment
#check @Ethica.Proofs.I.p23
#check @Ethica.Proofs.I.viaLimit
#check @Ethica.Proofs.I.TextualLimits.rotation

-- §4 | Parallelism of contents and formal causes
#check @Ethica.Proofs.II.contentIff
#check @Ethica.Proofs.II.MutualA4.contents
#check @Ethica.Proofs.II.TextualLimits.channelCost
#check @Ethica.Proofs.II.TextualLimits.crossChannel
#check @Ethica.Proofs.II.EmbodimentAudit.actCost
#check @Ethica.Proofs.II.EmbodimentAudit.tower
#check @Ethica.Proofs.II.EmbodimentAudit.jointObstruction

-- §5 | Access, membership and the four adequacy tests
#check @Ethica.Proofs.II.SourceClosure.observationIff
#check @Ethica.Proofs.II.KnowledgeAudit.switch
#check @Ethica.Proofs.II.KnowledgeAudit.reflect
#check @Ethica.Proofs.II.CompositeActivity.preserves
#check @Ethica.Proofs.II.CompositeActivity.least
#check @Ethica.Proofs.II.CompositeActivity.focusedLimit
#check @Ethica.Proofs.II.CompositeActivity.p12Composite
#check @Ethica.Proofs.II.CompositeActivity.p22Composite
#check @Ethica.Proofs.II.CompositeActivity.example22
#check @Ethica.Proofs.II.p15Strict
#check @Ethica.Proofs.II.TextualLimits.includeParts
#check @Ethica.Proofs.II.TextualLimits.sharedPart
#check @Ethica.Proofs.II.AdequacyBridges.relativeIff
#check @Ethica.Proofs.II.AdequacyBridges.determinedIff
#check @Ethica.Proofs.II.AdequacyBridges.fromRelative
#check @Ethica.Proofs.II.AdequacyBridges.fromGraph
#check @Ethica.Proofs.II.AdequacyBridges.direct
#check @Ethica.Proofs.II.AdequacyBridges.flat
#check @Ethica.Proofs.II.AdequacyBridges.mediated
#check @Ethica.Proofs.II.AdequacyBridges.terminal
#check @Ethica.Proofs.II.AdequacyBridges.unread
#check @Ethica.Proofs.II.AdequacyBridges.fromDecoder
#check @Ethica.Proofs.II.AdequacyBridges.hidden
#check @Ethica.Proofs.II.AdequacyBridges.decodingLimit
#check @Ethica.Proofs.II.CommonFeatures.markIff
#check @Ethica.Proofs.II.TextualLimits.everyView
#check @Ethica.Proofs.II.CommonFeaturesTests.hiddenCommon

-- §6 | Named acts, the recipe and first-kind judgment
#check @Ethica.Proofs.II.KnowledgeAudit.sunVerdict
#check @Ethica.Proofs.II.JointVerdict.oneQuestion
#check @Ethica.Proofs.II.JointVerdict.joint
#check @Ethica.Proofs.II.JointVerdict.recordIff
#check @Ethica.Proofs.II.JointVerdict.noDecoder
#check @Ethica.Proofs.II.JointVerdict.placement
#check @Ethica.Proofs.II.TextualLimits.ownStock
#check @Ethica.Proofs.II.TextualLimits.recipe
#check @Ethica.Proofs.II.TextualLimits.allKinds
#check @Ethica.Proofs.II.TextualLimits.imaginative
#check @Ethica.Proofs.II.VerdictTests.sameAnswers
#check @Ethica.Proofs.II.VerdictTests.surplus

-- §7 | Paired variations
#check @Ethica.Proofs.II.SharedSource.cost
#check @Ethica.Proofs.II.SharedSource.sourceCost
#check @Ethica.Proofs.II.SharedSource.shift
#check @Ethica.Proofs.II.SharedSource.rigidity
#check @Ethica.Proofs.II.IdentitySynthesis.growthConflict

-- §8 | Dated exercises and predecessors
#check @Ethica.Proofs.II.IdentitySynthesis.abundance
#check @Ethica.Proofs.II.SharedSource.oldCalendar
#check @Ethica.Proofs.II.BodilyJudgment.work
#check @Ethica.Proofs.II.BodilyJudgment.effective
#check @Ethica.Proofs.II.BodilyJudgment.predecessors

-- §9 | Agreement
#check @Ethica.Proofs.II.IdentitySynthesis.sensation
#check @Ethica.Proofs.II.IdentitySynthesis.judgment
#check @Ethica.Proofs.II.IdentitySynthesis.productionOrder
#check @Ethica.Proofs.II.IdentitySynthesis.totality

-- §10 | Quantifier restrictions
#check @Ethica.Proofs.I.ProductiveFamily.exactCost
#check @Ethica.Proofs.II.FixedSource.agreement
#check @Ethica.Proofs.II.FixedSource.regress
#check @Ethica.Proofs.II.RealizedReason.cost

-- §11 | Report sensitivity
#check @Ethica.Proofs.II.LiteralVerdict.rigidity
#check @Ethica.Proofs.II.LiteralVerdict.identity
#check @Ethica.Proofs.II.LiteralVerdict.limit

-- §12 | Changing question labels
#check @Ethica.Proofs.II.RenamedQuestions.identity
#check @Ethica.Proofs.II.RenamedQuestions.bounded
#check @Ethica.Proofs.II.RenamedQuestions.relay
#check @Ethica.Proofs.II.LiteralAudit.notEveryPermutation

-- §13 | What is preserved by replay
#check @Ethica.Proofs.II.LiteralAudit.activeOnly
#check @Ethica.Proofs.II.LiteralAudit.twoTables
#check @Ethica.Proofs.II.LiteralAudit.translationOutside
#check @Ethica.Proofs.II.LiteralAudit.silentMismatch
#check @Ethica.Proofs.II.LiteralAudit.noEquality
#check @Ethica.Proofs.II.ObservedIdentity.contrast
#check @Ethica.Proofs.II.ObservedIdentity.criterion

-- §14 | Joint result and limits
#check @Ethica.Proofs.II.CommonHistory.together
#check @Ethica.Proofs.II.CommonHistory.noCollapse
#check @Ethica.Proofs.II.CommonHistory.calendarCost
#check @Ethica.Proofs.II.CommonHistory.finiteCost
#check @Ethica.Proofs.II.ScheduleAudit.identicalSchedules

-- §15 | Alternative assumptions
#check @Ethica.Proofs.I.BasisAudit.strongerBasis
#check @Ethica.Proofs.I.BasisAudit.strongerWitness

-- §16 | Individuation
#check @Ethica.Proofs.I.p5
#check @Ethica.Proofs.II.p4
#check @Ethica.Proofs.II.p49
