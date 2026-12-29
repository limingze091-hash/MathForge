CREATE TABLE `research_notes` (
	`id` text PRIMARY KEY NOT NULL,
	`author` text NOT NULL,
	`stage` text NOT NULL,
	`body` text NOT NULL,
	`feedback` text DEFAULT '' NOT NULL,
	`version` integer NOT NULL,
	`changed` integer NOT NULL
);
--> statement-breakpoint
CREATE INDEX `research_stage` ON `research_notes` (`stage`,`changed`);--> statement-breakpoint
CREATE INDEX `research_author` ON `research_notes` (`author`,`changed`);